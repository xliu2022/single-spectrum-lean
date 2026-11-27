/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Scalar drift estimates for triangle removal

The variables are real-valued counts. The hypotheses isolate the elementary
edge, triangle and neighborhood-count estimates from the finite stochastic
process. The correction `36 / n^3` in the target increment is retained.
-/

@[expose] public section

namespace SingleSpectrum

variable {n p E e m q s : ℝ}

/-- Exact change of the common-neighbor target after deleting three edges. -/
theorem triangle_common_neighbor_target_decrement (hn : n ≠ 0) :
    n * p ^ 2 - n * (p - 6 / n ^ 2) ^ 2 = 12 * p / n - 36 / n ^ 3 := by
  field_simp [hn]; ring

/-- The same density update removes exactly three graph edges. -/
theorem triangle_edge_target_decrement (hn : n ≠ 0) :
    (n ^ 2 * p - n) / 2 - (n ^ 2 * (p - 6 / n ^ 2) - n) / 2 = 3 := by
  field_simp [hn]; ring

private theorem triangle_p_square_bounds (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1) :
    (1 : ℝ) / 10000 ≤ p ^ 2 ∧ p ^ 2 ≤ 1 := by
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hlo := mul_le_mul hp.1 hp.1 (by norm_num : (0 : ℝ) ≤ 1 / 100) hp0
  have hhi := mul_nonneg hp0 (sub_nonneg.mpr hp.2)
  constructor <;> nlinarith

/-- A deliberately loose positive lower bound for the number of available
triangles throughout the tracked density range. -/
theorem triangle_count_lower_bound
    (hn : 10000 ≤ n) (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ n / 100000000)
    (he : e = (n ^ 2 * p - n) / 2)
    (hq : e * (n * p ^ 2 - E) ≤ 3 * q ∧ 3 * q ≤ e * (n * p ^ 2 + E)) :
    n ^ 3 / 100000000 ≤ q := by
  have hn0 : 0 ≤ n := by linarith
  have hnn : 10000 * n ≤ n ^ 2 := by
    nlinarith [mul_nonneg hn0 (by linarith : 0 ≤ n - 10000)]
  have hnp : n ^ 2 / 100 ≤ n ^ 2 * p := by
    nlinarith [mul_le_mul_of_nonneg_left hp.1 (sq_nonneg n)]
  have helo : n ^ 2 / 400 ≤ e := by nlinarith [he]
  have he0 : 0 ≤ e := (by positivity : 0 ≤ n ^ 2 / 400).trans helo
  have hp2 := triangle_p_square_bounds hp
  have ht : n / 10000 ≤ n * p ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp2.1 hn0]
  have htlo : n / 20000 ≤ n * p ^ 2 - E := by linarith [hE.2]
  have hprod := mul_le_mul helo htlo (by positivity : 0 ≤ n / 20000) he0
  nlinarith [hq.1, pow_nonneg hn0 3]

/-- The triangle count differs from its cubic mean-field value by at most
one edge-normalization error plus the tracked common-neighbor error. -/
theorem triangle_count_approximation
    (hn : 10000 ≤ n) (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ n / 100000000)
    (he : e = (n ^ 2 * p - n) / 2)
    (hq : e * (n * p ^ 2 - E) ≤ 3 * q ∧ 3 * q ≤ e * (n * p ^ 2 + E)) :
    |q - n ^ 3 * p ^ 3 / 6| ≤ n ^ 2 * (E + 1) / 6 := by
  have hn0 : 0 ≤ n := by linarith
  have hp2 := triangle_p_square_bounds hp
  have hnp : n ^ 2 * p ≤ n ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 (sq_nonneg n)
  have hehi : 2 * e ≤ n ^ 2 := by nlinarith [he]
  have heE : 2 * e * E ≤ n ^ 2 * E :=
    mul_le_mul_of_nonneg_right hehi hE.1
  have hpp : n ^ 2 * p ^ 2 ≤ n ^ 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp2.2 (sq_nonneg n)
  have hpp0 : 0 ≤ n ^ 2 * p ^ 2 := mul_nonneg (sq_nonneg n) (sq_nonneg p)
  have hid : n ^ 3 * p ^ 3 = 2 * e * (n * p ^ 2) + n ^ 2 * p ^ 2 := by
    rw [he]
    ring
  apply abs_le.mpr
  constructor <;> nlinarith [hq.1, hq.2]

private theorem deletion_count_approximation_aux {t : ℝ}
    (hn : 0 ≤ n) (hE : 0 ≤ E) (ht : 0 ≤ t ∧ t ≤ n) (hEn : E ≤ n)
    (hfac : 0 ≤ 2 * t - 2 * E - 1)
    (hm : t - E ≤ m ∧ m ≤ t + E)
    (hs : m * (2 * t - 2 * E - 1) ≤ s ∧ s ≤ m * (2 * t + 2 * E)) :
    |s - 2 * t ^ 2| ≤ 6 * n * E + 2 * n := by
  have hslo := (mul_le_mul_of_nonneg_right hm.1 hfac).trans hs.1
  have hsup := hs.2.trans (mul_le_mul_of_nonneg_right hm.2
    (by linarith : 0 ≤ 2 * t + 2 * E))
  have htE : t * E ≤ n * E := mul_le_mul_of_nonneg_right ht.2 hE
  have hEE : E ^ 2 ≤ n * E := by
    nlinarith [mul_nonneg hE (sub_nonneg.mpr hEn)]
  have hnE : 0 ≤ n * E := mul_nonneg hn hE
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg E]

/-- The neighborhood-deletion numerator is close to its quartic mean-field
value. This estimate uses only the two interval hypotheses. -/
theorem triangle_deletion_count_approximation
    (hn : 10000 ≤ n) (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ n / 100000000)
    (hm : n * p ^ 2 - E ≤ m ∧ m ≤ n * p ^ 2 + E)
    (hs : m * (2 * n * p ^ 2 - 2 * E - 1) ≤ s ∧
      s ≤ m * (2 * n * p ^ 2 + 2 * E)) :
    |s - 2 * n ^ 2 * p ^ 4| ≤ 6 * n * E + 2 * n := by
  have hn0 : 0 ≤ n := by linarith
  have hp2 := triangle_p_square_bounds hp
  have htlo : n / 10000 ≤ n * p ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp2.1 hn0]
  have hthi : n * p ^ 2 ≤ n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp2.2 hn0
  have hfac : 0 ≤ 2 * (n * p ^ 2) - 2 * E - 1 := by linarith [hE.2]
  have hEn : E ≤ n := by linarith [hE.2]
  have h := deletion_count_approximation_aux hn0 hE.1
    ⟨mul_nonneg hn0 (sq_nonneg p), hthi⟩ hEn hfac hm
    (by simpa only [mul_assoc] using hs)
  have hid : 2 * (n * p ^ 2) ^ 2 = 2 * n ^ 2 * p ^ 4 := by ring
  simpa only [hid] using h

/-- The scalar error in one conditional drift step. The lower bound for `q`
ensures that every quotient is a genuine division by a positive count. -/
theorem triangle_removal_drift_estimate
    (hn : 10000 ≤ n) (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ n / 100000000)
    (he : e = (n ^ 2 * p - n) / 2)
    (hm : n * p ^ 2 - E ≤ m ∧ m ≤ n * p ^ 2 + E)
    (hq : e * (n * p ^ 2 - E) ≤ 3 * q ∧ 3 * q ≤ e * (n * p ^ 2 + E))
    (hs : m * (2 * n * p ^ 2 - 2 * E - 1) ≤ s ∧
      s ≤ m * (2 * n * p ^ 2 + 2 * E)) :
    |s / q - (12 * p / n - 36 / n ^ 3)| ≤
      1000000000 * (E + 1) / n ^ 2 := by
  have hnpos : 0 < n := by linarith
  have hn0 := hnpos.le
  have hnne : n ≠ 0 := ne_of_gt hnpos
  have hp0 : 0 ≤ p := by linarith [hp.1]
  have hE0 := hE.1
  have hqlo := triangle_count_lower_bound hn hp hE he hq
  have hqmin : 0 < n ^ 3 / 100000000 := by positivity
  have hqpos : 0 < q := hqmin.trans_le hqlo
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hqerr := triangle_count_approximation hn hp hE he hq
  have hserr := triangle_deletion_count_approximation hn hp hE hm hs
  have hd0 : 0 ≤ 12 * p / n := by positivity
  have hdhi : 12 * p / n ≤ 12 / n := by
    exact div_le_div_of_nonneg_right (by linarith [hp.2]) hn0
  have hqerr' : |n ^ 3 * p ^ 3 / 6 - q| ≤ n ^ 2 * (E + 1) / 6 := by
    rw [abs_sub_comm]
    exact hqerr
  have hterm : |(12 * p / n) * (n ^ 3 * p ^ 3 / 6 - q)| ≤ 2 * n * (E + 1) := by
    calc
      _ = (12 * p / n) * |n ^ 3 * p ^ 3 / 6 - q| := by
        rw [abs_mul, abs_of_nonneg hd0]
      _ ≤ (12 / n) * (n ^ 2 * (E + 1) / 6) :=
        mul_le_mul hdhi hqerr' (abs_nonneg _)
          (div_nonneg (by norm_num) hn0)
      _ = _ := by field_simp [hnne]; ring
  have hid : 2 * n ^ 2 * p ^ 4 = (12 * p / n) * (n ^ 3 * p ^ 3 / 6) := by
    field_simp [hnne]; ring
  have hdecomp : s - (12 * p / n) * q =
      (s - 2 * n ^ 2 * p ^ 4) + (12 * p / n) * (n ^ 3 * p ^ 3 / 6 - q) := by
    rw [hid]
    ring
  have hnum : |s - (12 * p / n) * q| ≤ 8 * n * (E + 1) := by
    calc
      _ = |(s - 2 * n ^ 2 * p ^ 4) + (12 * p / n) * (n ^ 3 * p ^ 3 / 6 - q)| :=
        congrArg abs hdecomp
      _ ≤ |s - 2 * n ^ 2 * p ^ 4| + |(12 * p / n) * (n ^ 3 * p ^ 3 / 6 - q)| :=
        abs_add_le _ _
      _ ≤ (6 * n * E + 2 * n) + 2 * n * (E + 1) := add_le_add hserr hterm
      _ ≤ 8 * n * (E + 1) := by nlinarith
  have hratio : |s / q - 12 * p / n| ≤ 800000000 * (E + 1) / n ^ 2 := by
    have heq : s / q - 12 * p / n = (s - (12 * p / n) * q) / q := by
      field_simp [hnne, hqne]
    rw [heq, abs_div, abs_of_pos hqpos]
    calc
      _ ≤ (8 * n * (E + 1)) / q := div_le_div_of_nonneg_right hnum hqpos.le
      _ ≤ (8 * n * (E + 1)) / (n ^ 3 / 100000000) :=
        div_le_div_of_nonneg_left (by positivity) hqmin hqlo
      _ = _ := by field_simp [hnne]; ring
  have hcorrection : 36 / n ^ 3 ≤ 36 * (E + 1) / n ^ 2 := by
    apply (div_le_div_iff₀ (pow_pos hnpos 3) (pow_pos hnpos 2)).mpr
    have hpowers : n ^ 2 ≤ n ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ n - 1)]
    have hEn3 : 0 ≤ E * n ^ 3 := mul_nonneg hE0 (pow_nonneg hn0 3)
    nlinarith
  calc
    _ = |(s / q - 12 * p / n) + 36 / n ^ 3| := by congr 1; ring
    _ ≤ |s / q - 12 * p / n| + |36 / n ^ 3| := abs_add_le _ _
    _ = |s / q - 12 * p / n| + 36 / n ^ 3 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (36 : ℝ) / n ^ 3)]
    _ ≤ 800000000 * (E + 1) / n ^ 2 + 36 * (E + 1) / n ^ 2 :=
      add_le_add hratio hcorrection
    _ = (800000000 + 36) * (E + 1) / n ^ 2 := by ring
    _ ≤ 1000000000 * (E + 1) / n ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by linarith : 0 ≤ E + 1)) (sq_nonneg n)

/-- Both scalar bounds packaged for the finite triangle-removal process. -/
theorem triangle_removal_drift_bounds
    (hn : 10000 ≤ n) (hp : (1 : ℝ) / 100 ≤ p ∧ p ≤ 1)
    (hE : 0 ≤ E ∧ E ≤ n / 100000000)
    (he : e = (n ^ 2 * p - n) / 2)
    (hm : n * p ^ 2 - E ≤ m ∧ m ≤ n * p ^ 2 + E)
    (hq : e * (n * p ^ 2 - E) ≤ 3 * q ∧ 3 * q ≤ e * (n * p ^ 2 + E))
    (hs : m * (2 * n * p ^ 2 - 2 * E - 1) ≤ s ∧
      s ≤ m * (2 * n * p ^ 2 + 2 * E)) :
    n ^ 3 / 100000000 ≤ q ∧
      |s / q - (12 * p / n - 36 / n ^ 3)| ≤ 1000000000 * (E + 1) / n ^ 2 :=
  ⟨triangle_count_lower_bound hn hp hE he hq,
    triangle_removal_drift_estimate hn hp hE he hm hq hs⟩

end SingleSpectrum
