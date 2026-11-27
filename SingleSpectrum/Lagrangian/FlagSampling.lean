/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FiniteGram
public import SingleSpectrum.Lagrangian.Sampling
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Perm

/-! # Exact finite flag averaging

Independent weighted samples split into a root and two identically
distributed extensions. Positive semidefinite flag kernels consequently
have nonnegative expectation. Symmetrizing over sample positions preserves
this expectation, and any pointwise edge-count certificate then bounds the
actual hypergraph edge polynomial.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open scoped BigOperators

variable {r m n : ℕ} {V I J F : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype F]

local instance flagSamplingPermFintype : Fintype (Equiv.Perm I) := fintypePerm

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sampleWeight_append (x : V → ℝ) (a : Fin m → V) (b : Fin n → V) :
    sampleWeight x (Fin.append a b) = sampleWeight x a * sampleWeight x b := by
  unfold sampleWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

omit [DecidableEq V] in
/-- Exact factorization of the independent distribution under tuple concatenation. -/
theorem sum_sampleWeight_append (x : V → ℝ) (Z : (Fin (m + n) → V) → ℝ) :
    (∑ f, sampleWeight x f * Z f) =
      ∑ a : Fin m → V, ∑ b : Fin n → V,
        sampleWeight x a * sampleWeight x b * Z (Fin.append a b) := by
  classical
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change sampleWeight x (Fin.append a b) * Z (Fin.append a b) = _
  rw [sampleWeight_append]

omit [DecidableEq V] in
/-- A root-dependent positive semidefinite kernel has nonnegative expectation
when its two extensions are sampled independently with the same weights. -/
theorem sum_sampleWeight_rooted_kernel_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (Q : (Fin m → V) → F → F → ℝ)
    (feature : (Fin m → V) → (Fin n → V) → F)
    (hQ : ∀ a, QuadraticNonnegative (Q a))
    (Z : (Fin (m + (n + n)) → V) → ℝ)
    (hZ : ∀ a b c, Z (Fin.append a (Fin.append b c)) =
      Q a (feature a b) (feature a c)) :
    0 ≤ ∑ f, sampleWeight x f * Z f := by
  classical
  rw [sum_sampleWeight_append]
  have hsplit (a : Fin m → V) :
      (∑ d : Fin (n + n) → V,
        sampleWeight x a * sampleWeight x d * Z (Fin.append a d)) =
      sampleWeight x a * ∑ b : Fin n → V, ∑ c : Fin n → V,
        sampleWeight x b * sampleWeight x c * Q a (feature a b) (feature a c) := by
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    rw [sum_sampleWeight_append]
    simp only [hZ, mul_assoc]
  apply Finset.sum_nonneg
  intro a _
  rw [hsplit]
  exact mul_nonneg (sampleWeight_nonneg hx a)
    ((hQ a).independent_samples (sampleWeight x) (feature a))

omit [DecidableEq V] in
/-- Reordering the sample positions preserves independent sample weights. -/
theorem sum_sampleWeight_comp_perm (x : V → ℝ) (σ : Equiv.Perm I)
    (Z : (I → V) → ℝ) :
    (∑ f : I → V, sampleWeight x f * Z (f ∘ σ)) =
      ∑ f : I → V, sampleWeight x f * Z f := by
  classical
  let e : (I → V) ≃ (I → V) := Equiv.arrowCongr σ.symm (Equiv.refl V)
  have he (f : I → V) : e f = f ∘ σ := rfl
  have hw (f : I → V) : sampleWeight x (f ∘ σ) = sampleWeight x f :=
    Equiv.prod_comp σ (fun i => x (f i))
  simpa only [he, hw] using e.sum_comp (fun f => sampleWeight x f * Z f)

omit [Fintype V] in
/-- Pulling back a uniform hypergraph twice agrees with the composite map.
Uniformity supplies injectivity on any preimage that is an edge. -/
@[simp] theorem samplePullback_comp (G : RGraph r V) (f : I → V) (g : J → I) :
    (G.samplePullback f).samplePullback g = G.samplePullback (f ∘ g) := by
  classical
  apply RGraph.ext
  ext e
  simp only [mem_samplePullback, Finset.image_image]
  constructor
  · rintro ⟨he, _, hmem⟩
    exact ⟨he, hmem⟩
  · rintro ⟨he, hmem⟩
    refine ⟨he, ?_, hmem⟩
    have hcard := G.uniform _ hmem
    have hle : (e.image g).card ≤ e.card := Finset.card_image_le
    have hge : (e.image (f ∘ g)).card ≤ (e.image g).card := by
      rw [← Finset.image_image]
      exact Finset.card_image_le
    omega

/-- Relabeling the sample positions does not change the number of edges. -/
@[simp] theorem card_edges_samplePullback_perm (H : RGraph r I) (σ : Equiv.Perm I) :
    (H.samplePullback σ).edges.card = H.edges.card := by
  classical
  have heq : (H.samplePullback σ).edges.image (Finset.image σ) = H.edges := by
    ext e
    constructor
    · rintro he
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      exact (mem_samplePullback.mp hd).2
    · intro he
      refine Finset.mem_image.mpr ⟨e.image σ.symm, ?_, ?_⟩
      · apply mem_samplePullback.mpr
        constructor
        · rw [Finset.card_image_of_injective _ σ.symm.injective, H.uniform e he]
        · simpa [Finset.image_image] using he
      · simp [Finset.image_image]
  have hc := Finset.card_image_of_injective (H.samplePullback σ).edges
    (Finset.image_injective σ.injective)
  rw [heq] at hc
  exact hc.symm

/-- A score summed over all permutations is invariant under any further
relabeling. This holds for arbitrary additive score values, including the
integer scores used in exact finite certificates. -/
theorem sum_score_samplePullback_perm {M : Type*} [AddCommMonoid M]
    (H : RGraph r I) (σ : Equiv.Perm I) (score : RGraph r I → M) :
    (∑ τ : Equiv.Perm I, score ((H.samplePullback σ).samplePullback τ)) =
      ∑ τ : Equiv.Perm I, score (H.samplePullback τ) := by
  classical
  let e : Equiv.Perm I ≃ Equiv.Perm I :=
    { toFun := fun τ => τ.trans σ
      invFun := fun τ => τ.trans σ.symm
      left_inv := by intro τ; ext i; simp
      right_inv := by intro τ; ext i; simp }
  have he (τ : Equiv.Perm I) : (e τ : I → I) = σ ∘ τ := rfl
  simpa only [he, samplePullback_comp] using
    e.sum_comp (fun τ => score (H.samplePullback τ))

/-- The coordinate map selecting the roots of a rooted two-extension sample. -/
def flagRootPositions (m n : ℕ) : Fin m → Fin (m + (n + n)) := Fin.castAdd (n + n)

/-- The roots followed by the first extension. -/
def flagLeftPositions (m n : ℕ) : Fin (m + n) → Fin (m + (n + n)) :=
  Fin.append (flagRootPositions m n) (fun i => Fin.natAdd m (Fin.castAdd n i))

/-- The roots followed by the second extension. -/
def flagRightPositions (m n : ℕ) : Fin (m + n) → Fin (m + (n + n)) :=
  Fin.append (flagRootPositions m n) (fun i => Fin.natAdd m (Fin.natAdd n i))

/-- A local flag score formed from two extensions of the same root graph. -/
def rootedFlagScore (Q : RGraph r (Fin m) → F → F → ℝ)
    (feature : RGraph r (Fin (m + n)) → F) (H : RGraph r (Fin (m + (n + n)))) : ℝ :=
  Q (H.samplePullback (flagRootPositions m n))
    (feature (H.samplePullback (flagLeftPositions m n)))
    (feature (H.samplePullback (flagRightPositions m n)))

/-- Actual graph flag scores satisfy the rooted independent-kernel inequality. -/
theorem sum_sampleWeight_rootedFlagScore_nonneg (G : RGraph r V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (Q : RGraph r (Fin m) → F → F → ℝ)
    (feature : RGraph r (Fin (m + n)) → F)
    (hQ : ∀ H, QuadraticNonnegative (Q H)) :
    0 ≤ ∑ f : Fin (m + (n + n)) → V,
      sampleWeight x f * rootedFlagScore Q feature (G.samplePullback f) := by
  apply sum_sampleWeight_rooted_kernel_nonneg hx
    (fun a => Q (G.samplePullback a))
    (fun a b => feature (G.samplePullback (Fin.append a b)))
    (fun a => hQ (G.samplePullback a))
  intro a b c
  have hroot : Fin.append a (Fin.append b c) ∘ flagRootPositions m n = a := by
    funext i
    simp only [Function.comp_apply, flagRootPositions, Fin.append_left]
  have hleft : Fin.append a (Fin.append b c) ∘ flagLeftPositions m n =
      Fin.append a b := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, flagLeftPositions, flagRootPositions,
        Fin.append_left, Fin.append_right]
  have hright : Fin.append a (Fin.append b c) ∘ flagRightPositions m n =
      Fin.append a c := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, flagRightPositions, flagRootPositions,
        Fin.append_left, Fin.append_right]
  simp only [rootedFlagScore, samplePullback_comp, hroot, hleft, hright]

/-- The exact expectation of a score symmetrized over all sample positions. -/
theorem sum_sampleWeight_symmetrized_score (G : RGraph r V) (x : V → ℝ)
    (score : RGraph r I → ℝ) :
    (∑ f : I → V, sampleWeight x f *
      ∑ σ : Equiv.Perm I, score ((G.samplePullback f).samplePullback σ)) =
      (Fintype.card (Equiv.Perm I) : ℝ) *
        ∑ f : I → V, sampleWeight x f * score (G.samplePullback f) := by
  classical
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hσ (σ : Equiv.Perm I) :
      (∑ f : I → V, sampleWeight x f * score ((G.samplePullback f).samplePullback σ)) =
      ∑ f : I → V, sampleWeight x f * score (G.samplePullback f) := by
    simp only [samplePullback_comp]
    exact sum_sampleWeight_comp_perm x σ (fun f => score (G.samplePullback f))
  simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_sampleWeight_symmetrized_score_nonneg (G : RGraph r V) (x : V → ℝ)
    (score : RGraph r I → ℝ)
    (hs : 0 ≤ ∑ f : I → V, sampleWeight x f * score (G.samplePullback f)) :
    0 ≤ ∑ f : I → V, sampleWeight x f *
      ∑ σ : Equiv.Perm I, score ((G.samplePullback f).samplePullback σ) := by
  rw [sum_sampleWeight_symmetrized_score]
  exact mul_nonneg (Nat.cast_nonneg _) hs

/-- A pointwise finite certificate with a nonnegative expected correction term
bounds the hypergraph polynomial without asymptotic collision errors. -/
theorem polynomial_le_of_sample_score_bound (G : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) (score : RGraph r I → ℝ)
    {c d : ℝ} (hc : 0 < c) (hr : r ≤ Fintype.card I)
    (hs : 0 ≤ ∑ f : I → V, sampleWeight x f * score (G.samplePullback f))
    (hb : ∀ f : I → V, c * ((G.samplePullback f).edges.card : ℝ) +
      score (G.samplePullback f) ≤ c * ((Fintype.card I).choose r : ℝ) * d) :
    G.polynomial x ≤ d := by
  have hchoose : (0 : ℝ) < (Fintype.card I).choose r := by
    exact_mod_cast Nat.choose_pos hr
  have hav := Finset.sum_le_sum (fun f (_ : f ∈ (Finset.univ : Finset (I → V))) =>
    mul_le_mul_of_nonneg_left (hb f) (sampleWeight_nonneg hx.1 f))
  have hleft : (∑ f : I → V, sampleWeight x f *
      (c * ((G.samplePullback f).edges.card : ℝ) + score (G.samplePullback f))) =
      c * ((Fintype.card I).choose r : ℝ) * G.polynomial x +
        ∑ f : I → V, sampleWeight x f * score (G.samplePullback f) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [mul_assoc, ← G.expected_sample_edges hx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hleft, ← Finset.sum_mul, sum_sampleWeight_eq_one hx, one_mul] at hav
  have hbound : c * ((Fintype.card I).choose r : ℝ) * G.polynomial x ≤
      c * ((Fintype.card I).choose r : ℝ) * d := le_trans (le_add_of_nonneg_right hs) hav
  exact le_of_mul_le_mul_left hbound (mul_pos hc hchoose)

end SingleSpectrum.RGraph
