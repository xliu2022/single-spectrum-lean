/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Substitution
public import SingleSpectrum.Lagrangian.Sampling
public import SingleSpectrum.Analysis.FivePart

/-! # Exact Lagrangian of the actual five-part construction -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Fin 5 → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def partMass (x : Sigma V → ℝ) (i : Fin 5) : ℝ := ∑ v : V i, x ⟨i, v⟩

omit [∀ i, DecidableEq (V i)] in
theorem partMass_mem_simplex {x : Sigma V → ℝ} (hx : x ∈ probabilitySimplex (Sigma V)) :
    partMass x ∈ probabilitySimplex (Fin 5) := by
  refine ⟨fun i => Finset.sum_nonneg (fun v _ => hx.1 ⟨i, v⟩), ?_⟩
  simpa only [partMass, Fintype.sum_sigma] using hx.2

omit [∀ i, DecidableEq (V i)] in
theorem pushWeight_fst (x : Sigma V → ℝ) : pushWeight Sigma.fst x = partMass x := by
  funext i
  unfold pushWeight partMass
  rw [Finset.sum_filter, Fintype.sum_sigma]
  calc
    (∑ j : Fin 5, ∑ v : V j, if j = i then x ⟨j, v⟩ else 0) =
        ∑ v : V i, if i = i then x ⟨i, v⟩ else 0 := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        simp [hji]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    _ = _ := by simp

/-- On five vertices the complete triple polynomial is precisely `6 e₃`. -/
theorem polynomial_complete_five (x : Fin 5 → ℝ) :
    (complete : RGraph 3 (Fin 5)).polynomial x = 6 * thirdElementary x := by
  have he : (complete : RGraph 3 (Fin 5)).edges =
      {{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4},
       {0,3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}} := by decide
  simp (disch := decide) [polynomial, he, thirdElementary, Finset.sum_insert, Finset.prod_insert]
  ring

theorem polynomial_crossingParts (x : Sigma V → ℝ) :
    (crossingParts (V := V)).polynomial x = 6 * thirdElementary (partMass x) := by
  rw [crossingParts, polynomial_samplePullback, pushWeight_fst, polynomial_complete_five]

/-- Exact decomposition into internal contributions and the crossing triples. -/
theorem polynomial_substitution (H : ∀ i, RGraph 3 (V i)) (x : Sigma V → ℝ) :
    (substitution H).polynomial x =
      (∑ i, (H i).polynomial (fun v => x ⟨i, v⟩)) + 6 * thirdElementary (partMass x) := by
  have hsum : (∑ e ∈ Finset.univ.biUnion (fun i => (internalPart H i).edges), ∏ v ∈ e, x v) =
      ∑ i, ∑ e ∈ (internalPart H i).edges, ∏ v ∈ e, x v := by
    apply Finset.sum_biUnion
    intro i _ j _ hij
    exact internalPart_edges_disjoint H hij
  unfold polynomial substitution
  dsimp only
  rw [Finset.sum_union (internal_crossing_disjoint H), hsum, mul_add]
  rw [Finset.mul_sum]
  have hcross := polynomial_crossingParts x
  change (Nat.factorial 3 : ℝ) *
    (∑ e ∈ (crossingParts (V := V)).edges, ∏ v ∈ e, x v) = _ at hcross
  rw [hcross]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (H i).polynomial_map (Function.Embedding.sigmaMk i) x

theorem lagrangian_substitution_le [∀ i, Nonempty (V i)] (H : ∀ i, RGraph 3 (V i)) :
    (substitution H).lagrangian ≤ fivePart (fun i => (H i).lagrangian) := by
  obtain ⟨v⟩ : Nonempty (V 0) := inferInstance
  let : Nonempty (Sigma V) := ⟨⟨0, v⟩⟩
  apply (substitution H).lagrangian_le
  intro x hx
  rw [polynomial_substitution]
  calc
    (∑ i, (H i).polynomial (fun v => x ⟨i, v⟩)) + 6 * thirdElementary (partMass x) ≤
        (∑ i, (H i).lagrangian * partMass x i ^ 3) + 6 * thirdElementary (partMass x) := by
      apply add_le_add _ le_rfl
      apply Finset.sum_le_sum
      intro i _
      simpa only [partMass, mul_comm] using
        (H i).polynomial_le_mass_pow_lagrangian (by norm_num) (fun v => hx.1 ⟨i, v⟩)
    _ ≤ fivePart (fun i => (H i).lagrangian) :=
      objective_le_fivePart _ (partMass_mem_simplex hx)

/-- The variational value is realized by choosing optimal internal weightings
and an optimal vector of part masses. -/
theorem fivePart_le_lagrangian_substitution [∀ i, Nonempty (V i)]
    (H : ∀ i, RGraph 3 (V i)) :
    fivePart (fun i => (H i).lagrangian) ≤ (substitution H).lagrangian := by
  classical
  choose y hy hopt using fun i => (H i).exists_optimal
  obtain ⟨m, hm, hmax⟩ := fivePart_exists (fun i => (H i).lagrangian)
  let x : Sigma V → ℝ := fun z => m z.fst * y z.fst z.snd
  have hsum (i : Fin 5) : (∑ v : V i, x ⟨i, v⟩) = m i := by
    dsimp [x]
    rw [← Finset.mul_sum, (hy i).2, mul_one]
  have hx : x ∈ probabilitySimplex (Sigma V) := by
    constructor
    · intro z
      exact mul_nonneg (hm.1 z.fst) ((hy z.fst).1 z.snd)
    · calc
        (∑ z, x z) = ∑ i, ∑ v : V i, x ⟨i, v⟩ := Fintype.sum_sigma _
        _ = ∑ i, m i := Finset.sum_congr rfl (fun i _ => hsum i)
        _ = 1 := hm.2
  have hmass : partMass x = m := funext hsum
  have hpoly : (substitution H).polynomial x =
      fivePartObjective (fun i => (H i).lagrangian) m := by
    rw [polynomial_substitution, hmass]
    unfold fivePartObjective
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (H i).polynomial (fun v => m i * y i v) = _
    rw [(H i).polynomial_mul, hopt i]
    ring
  calc
    fivePart (fun i => (H i).lagrangian) = (substitution H).polynomial x :=
      hmax.symm.trans hpoly.symm
    _ ≤ (substitution H).lagrangian := polynomial_le_lagrangian _ hx

/-- The exact Lagrangian identity for the actual five-part construction. The
nonemptiness assumption permits any maximizing vector of part masses. -/
theorem lagrangian_substitution [∀ i, Nonempty (V i)] (H : ∀ i, RGraph 3 (V i)) :
    (substitution H).lagrangian = fivePart (fun i => (H i).lagrangian) :=
  le_antisymm (lagrangian_substitution_le H) (fivePart_le_lagrangian_substitution H)

end SingleSpectrum.RGraph
