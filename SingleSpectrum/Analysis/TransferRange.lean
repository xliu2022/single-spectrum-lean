/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.CrossingDensity

/-! # Range bounds for the higher-uniformity transfer map -/

@[expose] public section

namespace SingleSpectrum
open Finset Set
open scoped BigOperators

namespace RGraph

theorem suspensionFactor_succ_le (k : ℕ) : suspensionFactor (k + 1) ≤ suspensionFactor k := by
  have heq : suspensionFactor (k + 1) =
      9 * ((k + 3).factorial : ℝ) / (2 * ((k : ℝ) + 4) ^ (k + 3)) := by
    unfold suspensionFactor
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [show (k : ℝ) + 1 + 3 = (k : ℝ) + 4 by ring, pow_succ]
    have hk : (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  unfold suspensionFactor
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem suspensionFactor_le_one (k : ℕ) : suspensionFactor k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih => exact (suspensionFactor_succ_le k).trans ih

end RGraph

theorem reinforcedCompleteMaximum_lt_one {r n : ℕ} {γ a : ℝ}
    (hr : 2 ≤ r) (h0 : 0 ≤ γ * a) (h1 : γ * a < 1) :
    reinforcedCompleteMaximum r n γ a < 1 := by
  obtain ⟨x, hx, hopt, hfirst⟩ := reinforcedCompleteMaximum_exists_large_first r n h0
  have hpos : 0 < x 0 := (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le hfirst
  have hpoly : (RGraph.complete : RGraph r (Fin (n + 1))).polynomial x ≤
      1 - ∑ i, (x i) ^ 2 := by
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ k => exact RGraph.polynomial_le_one_sub_sum_sq _ hx
  have hsq : (x 0) ^ 2 ≤ ∑ i, (x i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  have hpow : (x 0) ^ r ≤ (x 0) ^ 2 := pow_le_pow_of_le_one (hx.1 0) (simplex_le_one hx 0) hr
  have hmul := mul_le_mul_of_nonneg_left hpow h0
  have hgap := mul_pos (sub_pos.mpr h1) (sq_pos_of_pos hpos)
  unfold reinforcedCompleteObjective at hopt
  nlinarith

theorem transferMap_lt_one {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    transferMap r a < 1 := by
  apply reinforcedCompleteMaximum_lt_one hr (mul_nonneg (RGraph.suspensionFactor_pos _).le ha0)
  have h := mul_le_mul_of_nonneg_right (RGraph.suspensionFactor_le_one (r - 3)) ha0
  rw [one_mul] at h
  exact h.trans_lt ha1

theorem transferMap_range {r : ℕ} (hr : 2 ≤ r) {a : ℝ} (ha0 : 0 ≤ a)
    (ha : a < crossingDensity r) :
    a < crossingDensity r ∧ crossingDensity r ≤ transferMap r a ∧ transferMap r a < 1 := by
  refine ⟨ha, crossingDensity_le_transferMap r ha0, transferMap_lt_one hr ha0 ?_⟩
  have hp := (RGraph.complete : RGraph r (Fin (r * (r - 1) + 1))).polynomial_le_one
    RGraph.uniformWeight_mem_simplex
  rw [RGraph.polynomial_uniformWeight, RGraph.card_complete_edges] at hp
  simp only [Fintype.card_fin, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose] at hp
  exact ha.trans_le hp

end SingleSpectrum
