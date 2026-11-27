/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import SingleSpectrum.CommonTactics

/-! # Numerical inequalities for sparse cones

These are the explicit one-variable inequalities from Liu--Mubayi,
`The number 4/9 is a non-jump for 3-graphs`, Section 3.
The core threshold is used on the whole interval; the universal bound
`p_H(x) ≤ 1 - ∑ x_i²` deals with the large-square-mass region.
-/

@[expose] public section

namespace SingleSpectrum

noncomputable def sparseConeCore (ρ : ℝ) : ℝ :=
  (1 - ρ) * (1 - Real.sqrt (1 - ρ)) / 2

noncomputable def sparseConeCutoff : ℝ := (5 - 2 * Real.sqrt 3) / 9

@[fun_prop] theorem continuous_sparseConeCore : Continuous sparseConeCore := by
  unfold sparseConeCore
  fun_prop

theorem hasDerivAt_sparseConeCore {ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt sparseConeCore ((3 * Real.sqrt (1 - ρ) - 2) / 4) ρ := by
  have hc : 0 < 1 - ρ := sub_pos.mpr hρ
  have hs : 0 < Real.sqrt (1 - ρ) := Real.sqrt_pos.mpr hc
  have hs2 := Real.sq_sqrt hc.le
  have hlin : HasDerivAt (fun t : ℝ => 1 - t) (-1) ρ := by
    simpa using (hasDerivAt_id ρ).const_sub (1 : ℝ)
  have h := (hlin.mul ((hlin.sqrt hc.ne').const_sub (1 : ℝ))).div_const 2
  convert h using 1
  · rfl
  · field_simp
    nlinarith

theorem cubic_mass_le {u : ℝ} (hu : 0 ≤ u) : 3 * u ^ 2 * (1 - u) ≤ 4 / 9 := by
  have h : 0 ≤ (3 * u - 2) ^ 2 * (3 * u + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

/-- Optimizing the apex requires no derivative calculation: after replacing
`q` by the threshold, the objective is `3u²(1-u)` with `u=b√(1-ρ)`. -/
theorem cone_objective_le_of_core {b ρ q : ℝ}
    (hb : 0 ≤ b) (hρ : ρ ≤ 1) (hq : q ≤ sparseConeCore ρ) :
    3 * (1 - b) * b ^ 2 * (1 - ρ) + 6 * b ^ 3 * q ≤ 4 / 9 := by
  let s := Real.sqrt (1 - ρ)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  have heq : 3 * (1 - b) * b ^ 2 * (1 - ρ) + 6 * b ^ 3 * q =
      3 * (b * s) ^ 2 * (1 - b * s) +
        6 * b ^ 3 * (q - s ^ 2 * (1 - s) / 2) := by rw [← hs2]; ring
  have hq' : q - s ^ 2 * (1 - s) / 2 ≤ 0 := by
    rw [hs2]
    exact sub_nonpos.mpr hq
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0 : ℝ) ≤ 6 * b ^ 3) hq'
  rw [heq]
  linarith [cubic_mass_le (mul_nonneg hb hs)]

theorem sparseConeCutoff_pos : 0 < sparseConeCutoff := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  unfold sparseConeCutoff
  nlinarith

theorem sparseConeCutoff_lt_five_ninths : sparseConeCutoff < (5 : ℝ) / 9 := by
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  unfold sparseConeCutoff
  linarith

theorem sqrt_one_sub_sparseConeCutoff :
    Real.sqrt (1 - sparseConeCutoff) = (1 + Real.sqrt 3) / 3 := by
  apply (Real.sqrt_eq_iff_eq_sq (by linarith [sparseConeCutoff_lt_five_ninths])
    (by positivity)).mpr
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold sparseConeCutoff
  nlinarith

theorem sparseConeCore_cutoff : sparseConeCore sparseConeCutoff = 1 / 27 := by
  unfold sparseConeCore
  rw [sqrt_one_sub_sparseConeCutoff]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold sparseConeCutoff
  nlinarith

theorem cube_difference_nonneg {s t : ℝ} (hs : (2 : ℝ) / 3 ≤ s) (hst : s ≤ t) :
    t ^ 2 * (1 - t) ≤ s ^ 2 * (1 - s) := by
  have ht : (2 : ℝ) / 3 ≤ t := hs.trans hst
  have hcoef : 0 ≤ s ^ 2 + s * t + t ^ 2 - s - t := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht),
      mul_nonneg (by linarith : 0 ≤ s) (sub_nonneg.mpr hs),
      mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr ht)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) hcoef]

theorem one_twentyseventh_le_sparseConeCore {ρ : ℝ}
    (hlo : sparseConeCutoff ≤ ρ) (hhi : ρ ≤ 5 / 9) :
    1 / 27 ≤ sparseConeCore ρ := by
  let s := Real.sqrt (1 - ρ)
  let t := Real.sqrt (1 - sparseConeCutoff)
  have hs2 : s ^ 2 = 1 - ρ := Real.sq_sqrt (by linarith)
  have ht2 : t ^ 2 = 1 - sparseConeCutoff :=
    Real.sq_sqrt (by linarith [sparseConeCutoff_lt_five_ninths])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : (2 : ℝ) / 3 ≤ s := by nlinarith
  have hst : s ≤ t := Real.sqrt_le_sqrt (by linarith)
  have h := cube_difference_nonneg hs hst
  have hc := sparseConeCore_cutoff
  unfold sparseConeCore at *
  change (1 - sparseConeCutoff) * (1 - t) / 2 = 1 / 27 at hc
  change 1 / 27 ≤ (1 - ρ) * (1 - s) / 2
  rw [← ht2] at hc
  rw [← hs2]
  linarith

theorem one_sub_div_six_le_sparseConeCore {ρ : ℝ}
    (hlo : (5 : ℝ) / 9 ≤ ρ) (hhi : ρ ≤ 1) :
    (1 - ρ) / 6 ≤ sparseConeCore ρ := by
  have hs2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - ρ)
  have hs0 := Real.sqrt_nonneg (1 - ρ)
  have hs : Real.sqrt (1 - ρ) ≤ (2 : ℝ) / 3 := by nlinarith
  unfold sparseConeCore
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - ρ) (sub_nonneg.mpr hs)]

theorem sparseConeCutoff_root_gt : (91 : ℝ) / 100 < (1 + Real.sqrt 3) / 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  nlinarith

theorem sparse_cone_cubic_positive {s : ℝ} (hs : (91 : ℝ) / 100 ≤ s) :
    0 < s ^ 3 + 10 * s ^ 2 - 11 * s + 1 := by
  have hc : 0 < s ^ 2 + (1091 : ℝ) / 100 * s - 10719 / 10000 := by
    nlinarith [sq_nonneg s]
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) hc.le]

theorem sparse_cone_discriminant_positive {s : ℝ}
    (hs0 : (91 : ℝ) / 100 ≤ s) (hs1 : s < 1) :
    3 * (1 - s ^ 2) ^ 2 <
      8 * ((1 - s) * (2 - s) / 2) *
        ((1 - s) * (2 - s) / 2 + (3 * s - 2) / 4) := by
  have h := mul_pos (sub_pos.mpr hs1) (sparse_cone_cubic_positive hs0)
  nlinarith

theorem positive_quadratic_of_discriminant {A B ρ y : ℝ}
    (hA : 0 < A) (hD : 3 * ρ ^ 2 < 8 * A * (A + B)) :
    0 < A / 3 * y ^ 2 - ρ * y + 2 * A + 2 * B := by
  by_contra h
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (by positivity : (0 : ℝ) ≤ 12 * A) (le_of_not_gt h)
  nlinarith [sq_nonneg (2 * A * y - 3 * ρ)]

/-- The numerical contradiction at the end of the low-square-mass argument. -/
theorem sparse_cone_low_rho_obstruction {s y : ℝ}
    (hs0 : (1 + Real.sqrt 3) / 3 ≤ s) (hs1 : s < 1) :
    (1 - s ^ 2) * y <
      ((y ^ 2 + 6) / 3) * ((1 - s) * (2 - s) / 2) +
        2 * ((3 * s - 2) / 4) := by
  have hA : 0 < (1 - s) * (2 - s) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hD := sparse_cone_discriminant_positive
    (sparseConeCutoff_root_gt.le.trans hs0) hs1
  have h := positive_quadratic_of_discriminant (y := y) hA hD
  nlinarith

end SingleSpectrum
