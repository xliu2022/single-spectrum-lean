/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Sampling
public import SingleSpectrum.Analysis.ColorThreshold
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Symmetrized tuple weights

Splitting one repeated label into an absent label cannot increase a monomial
averaged over all label permutations.  The proof uses monotonicity of finite
products, so it avoids a separate polynomial identity for multiplicities.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

variable {r n : ℕ}

def symmetricTupleWeight (x : Fin n → ℝ) (t : Fin r → Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), sampleWeight (x ∘ σ) t

theorem symmetricTupleWeight_reindex (x : Fin n → ℝ) (t : Fin r → Fin n)
    (τ : Equiv.Perm (Fin n)) :
    (∑ σ : Equiv.Perm (Fin n), sampleWeight (x ∘ (σ * τ)) t) = symmetricTupleWeight x t :=
  Equiv.sum_comp (Equiv.mulRight τ) (fun σ : Equiv.Perm (Fin n) => sampleWeight (x ∘ σ) t)

private theorem sampleWeight_entry_mul (x : Fin n → ℝ) (t : Fin r → Fin n)
    (p : Fin r) :
    sampleWeight x t = x (t p) * ∏ k ∈ (Finset.univ : Finset (Fin r)).erase p, x (t k) := by
  exact (Finset.mul_prod_erase Finset.univ (fun k => x (t k)) (Finset.mem_univ p)).symm

private theorem sampleWeight_update_entry (x : Fin n → ℝ) (t : Fin r → Fin n)
    (p : Fin r) (j : Fin n) :
    sampleWeight x (Function.update t p j) =
      x j * ∏ k ∈ (Finset.univ : Finset (Fin r)).erase p, x (t k) := by
  rw [sampleWeight_entry_mul x _ p,Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

private theorem tuple_split_pair_bound {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (t : Fin r → Fin n) (p : Fin r) {j : Fin n} (hj : ∀ k, t k ≠ j)
    (σ : Equiv.Perm (Fin n)) :
    sampleWeight (x ∘ σ) (Function.update t p j) +
        sampleWeight (x ∘ (σ * Equiv.swap (t p) j)) (Function.update t p j) ≤
      sampleWeight (x ∘ σ) t + sampleWeight (x ∘ (σ * Equiv.swap (t p) j)) t := by
  let σ' := σ * Equiv.swap (t p) j
  let P := ∏ k ∈ (Finset.univ : Finset (Fin r)).erase p, x (σ (t k))
  let Q := ∏ k ∈ (Finset.univ : Finset (Fin r)).erase p, x (σ' (t k))
  have hswap (k : Fin r) (hk : t k ≠ t p) : σ' (t k) = σ (t k) := by
    simp only [σ',Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hk (hj k)]
  have hP : x (σ j) * P + x (σ (t p)) * Q ≤ x (σ (t p)) * P + x (σ j) * Q := by
    rcases le_total (x (σ (t p))) (x (σ j)) with hxy | hyx
    · have hPQ : P ≤ Q := by
        apply Finset.prod_le_prod₀
        · intro k _; exact hx _
        · intro k _
          by_cases hk : t k = t p
          · simpa only [hk,σ',Equiv.Perm.mul_apply,Equiv.swap_apply_left] using hxy
          · rw [hswap k hk]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hPQ)]
    · have hQP : Q ≤ P := by
        apply Finset.prod_le_prod₀
        · intro k _; exact hx _
        · intro k _
          by_cases hk : t k = t p
          · simpa only [hk,σ',Equiv.Perm.mul_apply,Equiv.swap_apply_left] using hyx
          · rw [hswap k hk]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hQP)]
  rw [sampleWeight_update_entry,sampleWeight_update_entry,
    sampleWeight_entry_mul (x ∘ σ) t p,
    sampleWeight_entry_mul (x ∘ (σ * Equiv.swap (t p) j)) t p]
  simpa only [P,Q,σ',Function.comp_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_right,
    Equiv.swap_apply_left] using hP

/-- Averaging over the transposition of the repeated and absent labels. -/
theorem symmetricTupleWeight_split_le {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    (t : Fin r → Fin n) (p : Fin r) {j : Fin n} (hj : ∀ k, t k ≠ j) :
    symmetricTupleWeight x (Function.update t p j) ≤ symmetricTupleWeight x t := by
  have h := Finset.sum_le_sum (fun σ (_ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))) =>
    tuple_split_pair_bound hx t p hj σ)
  simp only [Finset.sum_add_distrib,symmetricTupleWeight_reindex] at h
  change symmetricTupleWeight x (Function.update t p j) +
      symmetricTupleWeight x (Function.update t p j) ≤
    symmetricTupleWeight x t + symmetricTupleWeight x t at h
  linarith

theorem symmetricTupleWeight_eq_of_injective (x : Fin n → ℝ)
    {t u : Fin r → Fin n} (ht : Function.Injective t) (hu : Function.Injective u) :
    symmetricTupleWeight x t = symmetricTupleWeight x u := by
  classical
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair t u ht hu
  have hterm (σ : Equiv.Perm (Fin n)) : sampleWeight (x ∘ (σ * τ)) t = sampleWeight (x ∘ σ) u := by
    unfold sampleWeight
    apply Finset.prod_congr rfl
    intro k _
    simp only [Function.comp_apply,Equiv.Perm.mul_apply,hτ]
  rw [← symmetricTupleWeight_reindex x t τ]
  exact Finset.sum_congr rfl (fun σ _ => hterm σ)

private theorem tupleRange_update_of_duplicate (t : Fin r → Fin n)
    {p q : Fin r} (hpq : p ≠ q) (ht : t p = t q) (j : Fin n) :
    tupleRange (Function.update t p j) = insert j (tupleRange t) := by
  ext a
  simp only [mem_tupleRange,Finset.mem_insert]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hkp : k = p
    · subst k
      exact Or.inl (by simpa using hk.symm)
    · exact Or.inr ⟨k,by simpa [Function.update_of_ne hkp] using hk⟩
  · rintro (rfl | ⟨k,hk⟩)
    · exact ⟨p,Function.update_self ..⟩
    · by_cases hkp : k = p
      · subst k
        exact ⟨q,by simpa [Function.update_of_ne hpq.symm] using ht.symm.trans hk⟩
      · exact ⟨k,by simpa [Function.update_of_ne hkp] using hk⟩

/-- Repeated splitting terminates at an injective tuple. -/
theorem exists_injective_symmetricTupleWeight_le (hrn : r ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (t : Fin r → Fin n) :
    ∃ u : Fin r → Fin n, Function.Injective u ∧ symmetricTupleWeight x u ≤ symmetricTupleWeight x t := by
  classical
  have haux : ∀ d : ℕ, ∀ t : Fin r → Fin n, r - (tupleRange t).card = d →
      ∃ u : Fin r → Fin n, Function.Injective u ∧ symmetricTupleWeight x u ≤ symmetricTupleWeight x t := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro t hd
      by_cases ht : Function.Injective t
      · exact ⟨t,ht,le_rfl⟩
      have hcardle : (tupleRange t).card ≤ r := by
        exact Finset.card_image_le.trans_eq (by simp)
      have hcardlt : (tupleRange t).card < r := by
        by_contra h
        have heq : (tupleRange t).card = (Finset.univ : Finset (Fin r)).card := by simp; omega
        apply ht
        intro a b hab
        exact Finset.card_image_iff.mp heq (Finset.mem_univ a) (Finset.mem_univ b) hab
      have hnotall : tupleRange t ≠ (Finset.univ : Finset (Fin n)) := by
        intro hall
        have hc := congrArg Finset.card hall
        simp only [Finset.card_univ,Fintype.card_fin] at hc
        omega
      have hex : ∃ j, j ∉ tupleRange t := by
        by_contra h
        push Not at h
        apply hnotall
        ext j
        simp [h j]
      obtain ⟨j,hj⟩ := hex
      have hmiss : ∀ k, t k ≠ j := by
        intro k hk
        exact hj (mem_tupleRange.mpr ⟨k,hk⟩)
      obtain ⟨p,q,hpq,htpq⟩ : ∃ p q, p ≠ q ∧ t p = t q := by
        simpa only [Function.Injective,not_forall,exists_prop,not_imp,not_not,and_comm] using ht
      let t' := Function.update t p j
      have hcard' : (tupleRange t').card = (tupleRange t).card + 1 := by
        rw [tupleRange_update_of_duplicate t hpq htpq,Finset.card_insert_of_notMem hj]
      have hlt : r - (tupleRange t').card < d := by omega
      obtain ⟨u,hu,hle⟩ := ih _ hlt t' rfl
      exact ⟨u,hu,hle.trans (symmetricTupleWeight_split_le hx t p hmiss)⟩
  exact haux _ t rfl

/-- Every symmetrized monomial has weight at least that of a rainbow tuple. -/
theorem symmetricTupleWeight_injective_le (hrn : r ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (t : Fin r → Fin n)
    {u : Fin r → Fin n} (hu : Function.Injective u) :
    symmetricTupleWeight x u ≤ symmetricTupleWeight x t := by
  obtain ⟨v,hv,hle⟩ := exists_injective_symmetricTupleWeight_le hrn hx t
  rw [symmetricTupleWeight_eq_of_injective x hu hv]
  exact hle

/-- Permutation averaging preserves the total weight of an invariant family
of tuples. -/
theorem sum_symmetricTupleWeight (x : Fin n → ℝ) (S : Finset (Fin r → Fin n))
    (hS : ∀ (σ : Equiv.Perm (Fin n)) t, σ ∘ t ∈ S ↔ t ∈ S) :
    (∑ t ∈ S, symmetricTupleWeight x t) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ t ∈ S, sampleWeight x t := by
  have hsum (σ : Equiv.Perm (Fin n)) :
      (∑ t ∈ S, sampleWeight (x ∘ σ) t) = ∑ t ∈ S, sampleWeight x t := by
    have hinj : Function.Injective (fun t : Fin r → Fin n => σ ∘ t) := by
      intro t u htu
      funext k
      exact σ.injective (congrFun htu k)
    have himage : S.image (fun t => σ ∘ t) = S := by
      ext t
      constructor
      · rintro ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        exact (hS σ u).mpr hu
      · intro ht
        refine Finset.mem_image.mpr ⟨σ.symm ∘ t,(hS σ.symm t).mpr ht,?_⟩
        funext k
        exact σ.apply_symm_apply _
    calc
      (∑ t ∈ S, sampleWeight (x ∘ σ) t) =
          ∑ t ∈ S.image (fun t => σ ∘ t), sampleWeight x t := by
        simpa only [sampleWeight,Function.comp_def] using
          (Finset.sum_image (s := S) (f := fun t => sampleWeight x t) hinj.injOn).symm
      _ = _ := by rw [himage]
  unfold symmetricTupleWeight
  rw [Finset.sum_comm]
  simp only [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

def constantTuples (r n : ℕ) : Finset (Fin r → Fin n) :=
  Finset.univ.image (fun c : Fin n => fun _ : Fin r => c)

def nonconstantTuples (r n : ℕ) : Finset (Fin r → Fin n) :=
  Finset.univ \ constantTuples r n

noncomputable def rainbowTuples (r n : ℕ) : Finset (Fin r → Fin n) :=
  Finset.univ.filter Function.Injective

@[simp] theorem mem_constantTuples {t : Fin r → Fin n} :
    t ∈ constantTuples r n ↔ ∃ c, ∀ k, t k = c := by
  simp only [constantTuples,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨c,hc⟩ => ⟨c,fun k => (congrFun hc k).symm⟩,
    fun ⟨c,hc⟩ => ⟨c,(funext hc).symm⟩⟩

@[simp] theorem mem_nonconstantTuples {t : Fin r → Fin n} :
    t ∈ nonconstantTuples r n ↔ ¬ ∃ c, ∀ k, t k = c := by
  simp [nonconstantTuples]

@[simp] theorem mem_rainbowTuples {t : Fin r → Fin n} :
    t ∈ rainbowTuples r n ↔ Function.Injective t := by
  classical
  simp [rainbowTuples]

theorem nonconstantTuples_invariant (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n) :
    σ ∘ t ∈ nonconstantTuples r n ↔ t ∈ nonconstantTuples r n := by
  simp only [mem_nonconstantTuples]
  apply not_congr
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨σ.symm c,fun k => σ.injective (by simpa using hc k)⟩
  · rintro ⟨c,hc⟩
    exact ⟨σ c,fun k => congrArg σ (hc k)⟩

theorem rainbowTuples_invariant (σ : Equiv.Perm (Fin n)) (t : Fin r → Fin n) :
    σ ∘ t ∈ rainbowTuples r n ↔ t ∈ rainbowTuples r n := by
  simp only [mem_rainbowTuples]
  exact ⟨fun h => h.of_comp,fun h => σ.injective.comp h⟩

private theorem constant_tuple_injective (hr : 0 < r) :
    Function.Injective (fun c : Fin n => fun _ : Fin r => c) := by
  intro a b hab
  exact congrFun hab ⟨0,hr⟩

theorem card_constantTuples (hr : 0 < r) : (constantTuples r n).card = n := by
  simp [constantTuples,Finset.card_image_of_injective _ (constant_tuple_injective hr)]

theorem card_nonconstantTuples (hr : 0 < r) : (nonconstantTuples r n).card = n ^ r - n := by
  rw [nonconstantTuples,Finset.card_sdiff_of_subset (Finset.subset_univ _),card_constantTuples hr]
  simp

theorem sum_weight_constantTuples (hr : 0 < r) (x : Fin n → ℝ) :
    (∑ t ∈ constantTuples r n, sampleWeight x t) = ∑ c, x c ^ r := by
  rw [constantTuples,Finset.sum_image (constant_tuple_injective hr).injOn]
  simp [sampleWeight]

theorem sum_weight_nonconstantTuples (hr : 0 < r) (x : Fin n → ℝ) :
    (∑ t ∈ nonconstantTuples r n, sampleWeight x t) = (∑ c, x c) ^ r - ∑ c, x c ^ r := by
  have h := Finset.sum_sdiff (s₁ := constantTuples r n)
    (s₂ := (Finset.univ : Finset (Fin r → Fin n))) (f := sampleWeight x) (Finset.subset_univ _)
  change (∑ t ∈ nonconstantTuples r n, sampleWeight x t) +
    (∑ t ∈ constantTuples r n, sampleWeight x t) = ∑ t, sampleWeight x t at h
  rw [sum_weight_constantTuples hr,sum_sampleWeight,Fintype.card_fin] at h
  linarith

theorem card_rainbowTuples : (rainbowTuples r n).card = n.descFactorial r := by
  classical
  let E : (Fin r ↪ Fin n) ≃ {t : Fin r → Fin n // Function.Injective t} := {
    toFun := fun f => ⟨f,f.injective⟩
    invFun := fun f => ⟨f.val,f.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  calc
    (rainbowTuples r n).card = Fintype.card {t : Fin r → Fin n // Function.Injective t} :=
      (Fintype.card_subtype Function.Injective).symm
    _ = Fintype.card (Fin r ↪ Fin n) := Fintype.card_congr E.symm
    _ = n.descFactorial r := by rw [Fintype.card_embedding_eq]; simp

theorem sum_weight_rainbowTuples (x : Fin n → ℝ) :
    (∑ t ∈ rainbowTuples r n, sampleWeight x t) =
      (complete : RGraph r (Fin n)).polynomial x := by
  classical
  rw [← edgeSampleMass_eq_polynomial]
  unfold rainbowTuples edgeSampleMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  have hiff : tupleRange t ∈ (complete : RGraph r (Fin n)).edges ↔ Function.Injective t := by
    rw [mem_complete]
    constructor
    · intro h a b hab
      have hc : (Finset.univ.image t).card = (Finset.univ : Finset (Fin r)).card := by
        simpa [tupleRange] using h
      exact Finset.card_image_iff.mp hc (Finset.mem_univ a) (Finset.mem_univ b) hab
    · intro h
      simpa [tupleRange] using Finset.card_image_of_injective Finset.univ h
  simp only [hiff]

/-- Cross-multiplied form of inequality (7.4). -/
theorem rainbow_weight_le_nonconstant_average (hr : 0 < r) (hrn : r ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ((n ^ r - n : ℕ) : ℝ) * (complete : RGraph r (Fin n)).polynomial x ≤
      (n.descFactorial r : ℝ) * ((∑ i, x i) ^ r - ∑ i, x i ^ r) := by
  let u : Fin r → Fin n := Fin.castLE hrn
  have hu : Function.Injective u := Fin.castLE_injective hrn
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ nonconstantTuples r n) =>
    symmetricTupleWeight_injective_le hrn hx t hu)
  rw [Finset.sum_const,nsmul_eq_mul,
    sum_symmetricTupleWeight x _ nonconstantTuples_invariant] at hsum
  have hrainbow : (rainbowTuples r n).card * symmetricTupleWeight x u =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ t ∈ rainbowTuples r n, sampleWeight x t := by
    calc
      _ = ∑ t ∈ rainbowTuples r n, symmetricTupleWeight x u := by simp
      _ = ∑ t ∈ rainbowTuples r n, symmetricTupleWeight x t :=
        Finset.sum_congr rfl (fun t ht => symmetricTupleWeight_eq_of_injective x hu (mem_rainbowTuples.mp ht))
      _ = _ := sum_symmetricTupleWeight x _ rainbowTuples_invariant
  have hperm : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hraw : (nonconstantTuples r n).card * (∑ t ∈ rainbowTuples r n, sampleWeight x t) ≤
      (rainbowTuples r n).card * (∑ t ∈ nonconstantTuples r n, sampleWeight x t) := by
    apply (mul_le_mul_iff_left₀ hperm).mp
    calc
      _ = (nonconstantTuples r n).card *
          ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ t ∈ rainbowTuples r n, sampleWeight x t) := by ring
      _ = (nonconstantTuples r n).card * ((rainbowTuples r n).card * symmetricTupleWeight x u) := by rw [hrainbow]
      _ = (rainbowTuples r n).card * ((nonconstantTuples r n).card * symmetricTupleWeight x u) := by ring
      _ ≤ (rainbowTuples r n).card * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ t ∈ nonconstantTuples r n, sampleWeight x t) :=
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ = _ := by ring
  simpa only [card_nonconstantTuples hr,card_rainbowTuples,sum_weight_nonconstantTuples hr,
    sum_weight_rainbowTuples] using hraw

/-- Inequality (7.4), in the normalized form used in Lemma 7.3. -/
theorem rainbow_polynomial_le_nonconstantTupleThreshold (hr : 2 ≤ r) (hrn : r ≤ n)
    (hn : 1 < n) {x : Fin n → ℝ} (hx : x ∈ probabilitySimplex (Fin n)) :
    (complete : RGraph r (Fin n)).polynomial x ≤
      nonconstantTupleThreshold r n * (1 - ∑ i, x i ^ r) := by
  have hden := nonconstantTuple_denominator_pos hr hn
  have hnpow : n ≤ n ^ r := by
    have hreal : (n : ℝ) ≤ (n : ℝ) ^ r := by linarith
    exact_mod_cast hreal
  have h := rainbow_weight_le_nonconstant_average (by omega) hrn hx.1
  rw [Nat.cast_sub hnpow,Nat.cast_pow,hx.2,one_pow] at h
  unfold nonconstantTupleThreshold
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hden).mpr
  nlinarith

end SingleSpectrum
