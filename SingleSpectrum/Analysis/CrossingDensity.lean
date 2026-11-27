/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.UniformityTransfer

/-! # The crossing density for `q = r(r-1)+1`

The lower bound above `1/2` is the finite collision/union-bound inequality,
proved as an inequality for a product of `1-tᵢ` with nonnegative `tᵢ ≤ 1`.
-/

@[expose] public section

namespace SingleSpectrum
open Finset Set
open scoped BigOperators

theorem one_sub_sum_le_prod_one_sub {I : Type*} (s : Finset I) (x : I → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0s : ∀ j ∈ s, 0 ≤ x j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have h1s : ∀ j ∈ s, x j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have h := mul_le_mul_of_nonneg_left (ih h0s h1s)
      (sub_nonneg.mpr (h1 i (Finset.mem_insert_self _ _)))
    have hp := mul_nonneg (h0 i (Finset.mem_insert_self _ _)) (Finset.sum_nonneg h0s)
    nlinarith

theorem two_mul_sum_range_cast (r : ℕ) :
    2 * (∑ i ∈ Finset.range r, (i : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ]; push_cast; nlinarith

noncomputable def crossingDensity (r : ℕ) : ℝ :=
  ((r * (r - 1) + 1).descFactorial r : ℝ) /
    ((r * (r - 1) + 1 : ℕ) : ℝ) ^ r

theorem crossingDensity_eq_prod (r : ℕ) (hqr : r ≤ r * (r - 1) + 1) :
    crossingDensity r = ∏ i ∈ Finset.range r,
      (1 - (i : ℝ) / ((r * (r - 1) + 1 : ℕ) : ℝ)) := by
  let q := r * (r - 1) + 1
  have hq : (q : ℝ) ≠ 0 := by dsimp only [q]; positivity
  change (q.descFactorial r : ℝ) / (q : ℝ) ^ r = _
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range r, ((q - i : ℕ) : ℝ) / (q : ℝ) := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      have hiq : i ≤ q := (Finset.mem_range.mp hi).le.trans hqr
      rw [Nat.cast_sub hiq]
      change ((q : ℝ) - i) / q = 1 - (i : ℝ) / q
      field_simp

/-- The strict threshold used in Section 7. -/
theorem crossingDensity_gt_half (r : ℕ) : (1 : ℝ) / 2 < crossingDensity r := by
  by_cases hr : r ≤ 1
  · interval_cases r <;> norm_num [crossingDensity]
  have hr1 : 1 ≤ r := by omega
  have hqr : r ≤ r * (r - 1) + 1 := by
    have h : r * 1 ≤ r * (r - 1) := Nat.mul_le_mul_left r (by omega)
    omega
  let q := r * (r - 1) + 1
  have hq : (0 : ℝ) < q := by dsimp only [q]; positivity
  have hqid : (q : ℝ) - 1 = (r : ℝ) * ((r : ℝ) - 1) := by
    dsimp only [q]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    ring
  have h0 (i : ℕ) (_hi : i ∈ Finset.range r) : 0 ≤ (i : ℝ) / q := by positivity
  have h1 (i : ℕ) (hi : i ∈ Finset.range r) : (i : ℝ) / q ≤ 1 := by
    apply (div_le_one hq).mpr
    exact_mod_cast ((Finset.mem_range.mp hi).le.trans hqr)
  have hs : 2 * (q : ℝ) * (∑ i ∈ Finset.range r, (i : ℝ) / q) = (q : ℝ) - 1 := by
    rw [← Finset.sum_div]
    calc
      _ = 2 * ∑ i ∈ Finset.range r, (i : ℝ) := by field_simp
      _ = _ := (two_mul_sum_range_cast r).trans hqid.symm
  have hslt : (∑ i ∈ Finset.range r, (i : ℝ) / q) < 1 / 2 := by
    by_contra h
    have hle : (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.range r, (i : ℝ) / q := le_of_not_gt h
    have hm := mul_le_mul_of_nonneg_left hle hq.le
    nlinarith
  have hp := one_sub_sum_le_prod_one_sub (Finset.range r) (fun i => (i : ℝ) / q) h0 h1
  rw [crossingDensity_eq_prod r hqr]
  change (1 : ℝ) / 2 < ∏ i ∈ Finset.range r, (1 - (i : ℝ) / q)
  linarith

theorem crossingDensity_le_transferMap (r : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    crossingDensity r ≤ transferMap r a := by
  have h := objective_le_reinforcedCompleteMaximum r (r * (r - 1))
    (RGraph.suspensionFactor (r - 3)) a RGraph.uniformWeight_mem_simplex
  have hp := (RGraph.complete : RGraph r (Fin (r * (r - 1) + 1))).polynomial_uniformWeight
  simp only [RGraph.card_complete_edges, Fintype.card_fin,
    ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose] at hp
  change (RGraph.complete : RGraph r (Fin (r * (r - 1) + 1))).polynomial
    RGraph.uniformWeight = crossingDensity r at hp
  unfold reinforcedCompleteObjective at h
  rw [hp] at h
  have hn : 0 ≤ RGraph.suspensionFactor (r - 3) * a *
      (RGraph.uniformWeight (V := Fin (r * (r - 1) + 1)) 0) ^ r := by
    apply mul_nonneg (mul_nonneg (RGraph.suspensionFactor_pos _).le ha)
    exact pow_nonneg (RGraph.uniformWeight_mem_simplex.1 0) _
  change crossingDensity r ≤ reinforcedCompleteMaximum r (r * (r - 1))
    (RGraph.suspensionFactor (r - 3)) a
  linarith

end SingleSpectrum
