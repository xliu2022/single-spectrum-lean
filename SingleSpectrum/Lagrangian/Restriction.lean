/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Sampling

/-! # Restricting probability vectors to their positive support

Zero extension preserves both the edge polynomial and every coordinate sum
whose summand vanishes at zero. This allows a maximum on a closed simplex to
be transported to a full-support maximum on a smaller hypergraph.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {r : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

/-- Extend a weighting on a vertex subset by zero on the other vertices. -/
noncomputable def extendWeight (s : Finset V) (y : s → ℝ) : V → ℝ :=
  pushWeight Subtype.val y

omit [Fintype V] in
@[simp] theorem extendWeight_apply_mem (s : Finset V) (y : s → ℝ) (v : s) :
    extendWeight s y v.val = y v := by
  classical
  unfold extendWeight pushWeight
  apply Finset.sum_eq_single v
  · intro u hu huv
    exact (huv (Subtype.ext (Finset.mem_filter.mp hu).2)).elim
  · intro hv
    exact (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

omit [Fintype V] in
@[simp] theorem extendWeight_apply_not_mem (s : Finset V) (y : s → ℝ) {v : V}
    (hv : v ∉ s) : extendWeight s y v = 0 := by
  classical
  unfold extendWeight pushWeight
  apply Finset.sum_eq_zero
  intro u hu
  exact (hv ((Finset.mem_filter.mp hu).2 ▸ u.property)).elim

theorem extendWeight_mem_simplex (s : Finset V) {y : s → ℝ}
    (hy : y ∈ probabilitySimplex s) : extendWeight s y ∈ probabilitySimplex V :=
  pushWeight_mem_simplex Subtype.val hy

theorem sum_extendWeight (s : Finset V) (y : s → ℝ) :
    (∑ v, extendWeight s y v) = ∑ v, y v :=
  sum_pushWeight Subtype.val y

theorem sum_comp_extendWeight (s : Finset V) (y : s → ℝ) (F : ℝ → ℝ)
    (hF : F 0 = 0) : (∑ v, F (extendWeight s y v)) = ∑ v : s, F (y v) := by
  calc
    _ = ∑ v ∈ s, F (extendWeight s y v) := by
      apply Eq.symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro v _ hv
      rw [extendWeight_apply_not_mem s y hv, hF]
    _ = ∑ v : s, F (extendWeight s y v.val) := (Finset.sum_coe_sort s _).symm
    _ = _ := by simp

theorem sum_sq_extendWeight (s : Finset V) (y : s → ℝ) :
    (∑ v, (extendWeight s y v) ^ 2) = ∑ v : s, (y v) ^ 2 :=
  sum_comp_extendWeight s y (fun t => t ^ 2) (by norm_num)

omit [Fintype V] in
theorem samplePullback_subtype_val (H : RGraph r V) (s : Finset V) :
    H.samplePullback (Subtype.val : s → V) = H.restrict s := by
  ext e
  simp only [mem_samplePullback, mem_restrict]
  constructor
  · exact And.right
  · intro he
    refine ⟨?_, he⟩
    have h := H.uniform (e.image Subtype.val) he
    rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h

/-- The restricted edge polynomial equals the original polynomial after zero extension. -/
theorem polynomial_restrict (H : RGraph r V) (s : Finset V) (y : s → ℝ) :
    (H.restrict s).polynomial y = H.polynomial (extendWeight s y) := by
  rw [← samplePullback_subtype_val]
  exact polynomial_samplePullback H Subtype.val y

/-- The original vector, viewed only on its positive coordinates. -/
noncomputable def restrictProbability (x : V → ℝ) : weightSupport x → ℝ :=
  fun v => x v.val

omit [DecidableEq V] in
@[simp] theorem restrictProbability_apply (x : V → ℝ) (v : weightSupport x) :
    restrictProbability x v = x v.val := rfl

omit [DecidableEq V] in
theorem restrictProbability_pos (x : V → ℝ) (v : weightSupport x) :
    0 < restrictProbability x v := by
  change 0 < x v.val
  exact mem_weightSupport.mp v.property

theorem extendWeight_restrictProbability_of_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    extendWeight (weightSupport x) (restrictProbability x) = x := by
  funext v
  by_cases hv : v ∈ weightSupport x
  · exact extendWeight_apply_mem (weightSupport x) (restrictProbability x) ⟨v, hv⟩
  · rw [extendWeight_apply_not_mem _ _ hv]
    have hv' : x v ≤ 0 := le_of_not_gt (fun h => hv (mem_weightSupport.mpr h))
    exact (le_antisymm hv' (hx v)).symm

theorem extendWeight_restrictProbability {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    extendWeight (weightSupport x) (restrictProbability x) = x :=
  extendWeight_restrictProbability_of_nonneg hx.1

theorem sum_restrictProbability_of_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (∑ v : weightSupport x, restrictProbability x v) = ∑ v, x v := by
  rw [← sum_extendWeight, extendWeight_restrictProbability_of_nonneg hx]

theorem sum_sq_restrictProbability_of_nonneg {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (∑ v : weightSupport x, (restrictProbability x v) ^ 2) = ∑ v, (x v) ^ 2 := by
  rw [← sum_sq_extendWeight, extendWeight_restrictProbability_of_nonneg hx]

theorem polynomial_restrictProbability_of_nonneg (H : RGraph r V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) :
    (H.restrict (weightSupport x)).polynomial (restrictProbability x) = H.polynomial x := by
  rw [polynomial_restrict, extendWeight_restrictProbability_of_nonneg hx]

theorem restrictProbability_mem_simplex {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    restrictProbability x ∈ probabilitySimplex (weightSupport x) := by
  refine ⟨fun v => (restrictProbability_pos x v).le, ?_⟩
  rw [← sum_extendWeight, extendWeight_restrictProbability hx]
  exact hx.2

theorem sum_sq_restrictProbability {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    (∑ v : weightSupport x, (restrictProbability x v) ^ 2) = ∑ v, (x v) ^ 2 := by
  rw [← sum_sq_extendWeight, extendWeight_restrictProbability hx]

theorem polynomial_restrictProbability (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    (H.restrict (weightSupport x)).polynomial (restrictProbability x) = H.polynomial x := by
  rw [polynomial_restrict, extendWeight_restrictProbability hx]

/-- A maximum of any function of the edge polynomial and the quadratic mass
remains a maximum after deleting its zero coordinates. -/
theorem restrictProbability_maximizes (H : RGraph r V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) (score : ℝ → ℝ → ℝ)
    (hmax : ∀ y ∈ probabilitySimplex V,
      score (H.polynomial y) (∑ v, (y v) ^ 2) ≤
        score (H.polynomial x) (∑ v, (x v) ^ 2)) :
    ∀ y ∈ probabilitySimplex (weightSupport x),
      score ((H.restrict (weightSupport x)).polynomial y) (∑ v, (y v) ^ 2) ≤
        score ((H.restrict (weightSupport x)).polynomial (restrictProbability x))
          (∑ v, (restrictProbability x v) ^ 2) := by
  intro y hy
  rw [polynomial_restrictProbability H hx, sum_sq_restrictProbability hx]
  have h := hmax (extendWeight (weightSupport x) y)
    (extendWeight_mem_simplex (weightSupport x) hy)
  rwa [← polynomial_restrict, sum_sq_extendWeight] at h

end SingleSpectrum.RGraph
