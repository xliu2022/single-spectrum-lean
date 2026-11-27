/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SingleSpectrum.CommonTactics

/-!
# The first fixed point of the five-part construction

This file proves the algebraic and order properties of the function `R` in
Lemma 6.2 of Chen--Liu, *Intervals in the closure of the single-hypergraph
Turán spectrum*.  These are unconditional real-analysis statements.
-/

@[expose] public section

namespace SingleSpectrum

/-- The quadratic whose positive root is the first fixed point. -/
def fixedPointPolynomial (a t : ℝ) : ℝ :=
  16 * t ^ 2 + 4 * (12 - a) * t - 27

/-- Formula (6.4) of the paper. -/
noncomputable def fixedPoint (a : ℝ) : ℝ :=
  (a - 12 + Real.sqrt ((a - 12) ^ 2 + 108)) / 8

/-- The explicit left endpoint of the interval in uniformity three. -/
noncomputable def intervalEndpoint : ℝ := (Real.sqrt 4891 - 52) / 36

theorem fixedPoint_discriminant_pos (a : ℝ) : 0 < (a - 12) ^ 2 + 108 := by
  positivity

theorem fixedPoint_pos (a : ℝ) : 0 < fixedPoint a := by
  have hs := Real.sq_sqrt (le_of_lt (fixedPoint_discriminant_pos a))
  have hn := Real.sqrt_nonneg ((a - 12) ^ 2 + 108)
  have hsq := sq_nonneg (a - 12)
  have hlt : 12 - a < Real.sqrt ((a - 12) ^ 2 + 108) := by
    by_contra h
    have he := le_of_not_gt h
    have hna : 0 ≤ 12 - a := hn.trans he
    have hmul := mul_le_mul he he hn hna
    nlinarith
  unfold fixedPoint
  linarith

theorem fixedPoint_equation (a : ℝ) :
    fixedPointPolynomial a (fixedPoint a) = 0 := by
  have hs := Real.sq_sqrt (le_of_lt (fixedPoint_discriminant_pos a))
  unfold fixedPointPolynomial fixedPoint
  nlinarith

theorem fixedPoint_factorization (a t : ℝ) :
    fixedPointPolynomial a t =
      (t - fixedPoint a) * (16 * (t + fixedPoint a) + 4 * (12 - a)) := by
  have h := fixedPoint_equation a
  unfold fixedPointPolynomial at *
  nlinarith

theorem fixedPoint_factor_pos {a t : ℝ} (ha : a < 12) (ht : 0 ≤ t) :
    0 < 16 * (t + fixedPoint a) + 4 * (12 - a) := by
  have h := fixedPoint_pos a
  linarith

theorem fixedPoint_lt_iff {a t : ℝ} (ha : a < 12) (ht : 0 ≤ t) :
    fixedPoint a < t ↔ 0 < fixedPointPolynomial a t := by
  rw [fixedPoint_factorization]
  have h := fixedPoint_factor_pos ha ht
  constructor
  · intro hlt
    exact mul_pos (sub_pos.mpr hlt) h
  · intro hlt
    exact sub_pos.mp ((mul_pos_iff_of_pos_right h).mp hlt)

theorem lt_fixedPoint_iff {a t : ℝ} (ha : a < 12) (ht : 0 ≤ t) :
    t < fixedPoint a ↔ fixedPointPolynomial a t < 0 := by
  rw [fixedPoint_factorization]
  have h := fixedPoint_factor_pos ha ht
  constructor
  · intro hlt
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) h
  · intro hlt
    have : t - fixedPoint a < 0 := by nlinarith
    linarith

theorem fixedPoint_le_iff {a t : ℝ} (ha : a < 12) (ht : 0 ≤ t) :
    fixedPoint a ≤ t ↔ 0 ≤ fixedPointPolynomial a t := by
  rw [fixedPoint_factorization]
  have h := fixedPoint_factor_pos ha ht
  exact (sub_nonneg : 0 ≤ t - fixedPoint a ↔ fixedPoint a ≤ t).symm.trans
    (mul_nonneg_iff_of_pos_right h).symm

theorem fixedPoint_eq_iff {a t : ℝ} (ha : a < 12) (ht : 0 ≤ t) :
    fixedPoint a = t ↔ fixedPointPolynomial a t = 0 := by
  rw [fixedPoint_factorization]
  have h := ne_of_gt (fixedPoint_factor_pos ha ht)
  constructor
  · intro he
    rw [← he, sub_self, zero_mul]
  · intro he
    have hz := (mul_eq_zero.mp he).resolve_right h
    exact (sub_eq_zero.mp hz).symm

theorem lt_fixedPoint {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2) :
    a < fixedPoint a := by
  apply (lt_fixedPoint_iff (by linarith) ha0).mpr
  have h1 : a - 1 / 2 < 0 := by linarith
  have h2 : 0 < a + 9 / 2 := by linarith
  have h := mul_neg_of_neg_of_pos h1 h2
  unfold fixedPointPolynomial
  nlinarith

theorem fixedPoint_lt_half {a : ℝ} (ha : a < 1 / 2) :
    fixedPoint a < 1 / 2 := by
  apply (fixedPoint_lt_iff (by linarith) (by norm_num)).mpr
  unfold fixedPointPolynomial
  nlinarith

@[fun_prop] theorem continuous_fixedPoint : Continuous fixedPoint := by
  unfold fixedPoint
  fun_prop

theorem strictMonoOn_fixedPoint : StrictMonoOn fixedPoint (Set.Iio 12) := by
  intro a ha b _ hab
  apply (fixedPoint_lt_iff ha (le_of_lt (fixedPoint_pos b))).mpr
  have hb := fixedPoint_equation b
  have hp := fixedPoint_pos b
  have hmul : 0 < (b - a) * fixedPoint b := mul_pos (sub_pos.mpr hab) hp
  unfold fixedPointPolynomial at *
  nlinarith

/-- A divided-difference formula; it also permits transfer of the spacing
condition in Proposition 6.4 without differentiating a square root. -/
theorem fixedPoint_difference {a b : ℝ} (ha : a < 12) :
    fixedPoint a - fixedPoint b =
      (a - b) * fixedPoint b / (4 * (fixedPoint a + fixedPoint b) + 12 - a) := by
  have haeq := fixedPoint_equation a
  have hbeq := fixedPoint_equation b
  have hpa := fixedPoint_pos a
  have hpb := fixedPoint_pos b
  have hd : 0 < 4 * (fixedPoint a + fixedPoint b) + 12 - a := by linarith
  apply (eq_div_iff (ne_of_gt hd)).mpr
  unfold fixedPointPolynomial at *
  nlinarith

theorem intervalEndpoint_pos : 0 < intervalEndpoint := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4891)
  have hn := Real.sqrt_nonneg (4891 : ℝ)
  unfold intervalEndpoint
  have : (52 : ℝ) < Real.sqrt 4891 := by nlinarith
  linarith

theorem intervalEndpoint_equation :
    fixedPointPolynomial (4 / 9) intervalEndpoint = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4891)
  unfold fixedPointPolynomial intervalEndpoint
  nlinarith

theorem fixedPoint_base : fixedPoint (4 / 9) = intervalEndpoint := by
  exact (fixedPoint_eq_iff (by norm_num) (le_of_lt intervalEndpoint_pos)).mpr
    intervalEndpoint_equation

theorem intervalEndpoint_gt_nine_twentieths : (9 : ℝ) / 20 < intervalEndpoint := by
  rw [← fixedPoint_base]
  apply (lt_fixedPoint_iff (by norm_num) (by norm_num)).mpr
  norm_num [fixedPointPolynomial]

theorem intervalEndpoint_lt_half : intervalEndpoint < (1 : ℝ) / 2 := by
  rw [← fixedPoint_base]
  exact fixedPoint_lt_half (by norm_num)

theorem intervalEndpoint_gt_base : (4 : ℝ) / 9 < intervalEndpoint := by
  linarith [intervalEndpoint_gt_nine_twentieths]

theorem fixedPoint_sub_base {a : ℝ} (ha : a < 12) :
    fixedPoint a - intervalEndpoint =
      (a - 4 / 9) * intervalEndpoint /
        (4 * (fixedPoint a + intervalEndpoint) + 12 - a) := by
  simpa only [fixedPoint_base] using fixedPoint_difference (b := 4 / 9) ha

theorem fixedPoint_gt_endpoint {a : ℝ} (ha : (4 : ℝ) / 9 < a) (ha' : a < 12) :
    intervalEndpoint < fixedPoint a := by
  rw [← fixedPoint_base]
  exact strictMonoOn_fixedPoint (by norm_num) ha' ha

/-- The fixed-point sequence inherits the ratio-one spacing condition.
The proof uses the exact divided-difference identity, rather than an
asymptotic Taylor expansion. -/
theorem tendsto_fixedPoint_spacing {a : ℕ → ℝ}
    (ha0 : ∀ n, (4 : ℝ) / 9 < a n) (ha12 : ∀ n, a n < 12)
    (ha : Filter.Tendsto a Filter.atTop (nhds (4 / 9)))
    (hspacing : Filter.Tendsto
      (fun n => (a (n + 1) - 4 / 9) / (a n - 4 / 9))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun n => (fixedPoint (a (n + 1)) - intervalEndpoint) /
        (fixedPoint (a n) - intervalEndpoint))
      Filter.atTop (nhds 1) := by
  let d : ℝ → ℝ := fun x => 4 * (fixedPoint x + intervalEndpoint) + 12 - x
  have hdpos (x : ℝ) (hx : x < 12) : 0 < d x := by
    dsimp [d]
    linarith [fixedPoint_pos x, intervalEndpoint_pos]
  have hdcont : Continuous d := by
    dsimp [d]
    fun_prop
  have hden := (hdcont.tendsto (4 / 9)).comp ha
  have hden' := hden.comp (Filter.tendsto_add_atTop_nat 1)
  have hd0 : d (4 / 9) ≠ 0 := ne_of_gt (hdpos _ (by norm_num))
  have heq :
      (fun n => (fixedPoint (a (n + 1)) - intervalEndpoint) /
        (fixedPoint (a n) - intervalEndpoint)) =
      (fun n => ((a (n + 1) - 4 / 9) / (a n - 4 / 9)) *
        (d (a n) / d (a (n + 1)))) := by
    funext n
    rw [fixedPoint_sub_base (ha12 (n + 1)), fixedPoint_sub_base (ha12 n)]
    have hdn : d (a n) ≠ 0 := ne_of_gt (hdpos _ (ha12 n))
    have hdn' : d (a (n + 1)) ≠ 0 := ne_of_gt (hdpos _ (ha12 (n + 1)))
    have han : a n - 4 / 9 ≠ 0 := ne_of_gt (sub_pos.mpr (ha0 n))
    change ((a (n + 1) - 4 / 9) * intervalEndpoint / d (a (n + 1))) /
        ((a n - 4 / 9) * intervalEndpoint / d (a n)) = _
    field_simp [hdn, hdn', han, ne_of_gt intervalEndpoint_pos]
  rw [heq]
  simpa only [div_self hd0, mul_one, Pi.div_apply, Function.comp_apply] using
    hspacing.mul (hden.div hden' hd0)

end SingleSpectrum
