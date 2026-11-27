/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FixedPoint
public import Mathlib.Topology.Order.Compact

/-!
# The one-variable five-part polynomial

This file contains the real-analysis portion of Lemmas 6.2 and 6.3.  It makes
no assertion that the reduced maximum equals the hypergraph construction;
that is the separate combinatorial optimization statement of Lemma 6.1.
-/

@[expose] public section

namespace SingleSpectrum

noncomputable section

/-- The polynomial in Lemma 6.1. -/
def fivePartPolynomial (a t u : ℝ) : ℝ :=
  (a + 6) / 16 * (1 - u) ^ 3 + 9 / 4 * u * (1 - u) ^ 2 + t * u ^ 3

/-- Maximum of the one-variable polynomial on the unit interval. -/
noncomputable def polynomialMaximum (a t : ℝ) : ℝ :=
  sSup (fivePartPolynomial a t '' Set.Icc 0 1)

/-- The right side of formula (6.1); the term `t` is already attained at `u=1`. -/
noncomputable def reducedFivePart (a t : ℝ) : ℝ := max a (polynomialMaximum a t)

/-- The point which kills the square in the fixed-point calculation. -/
def squareCenterWeight (t : ℝ) : ℝ := (3 - 4 * t) / (3 + 4 * t)

@[simp] theorem fivePartPolynomial_one (a t : ℝ) : fivePartPolynomial a t 1 = t := by
  norm_num [fivePartPolynomial]

theorem fivePartPolynomial_parameter_difference (a s t u : ℝ) :
    fivePartPolynomial a t u - fivePartPolynomial a s u = u ^ 3 * (t - s) := by
  unfold fivePartPolynomial
  ring

theorem fivePartPolynomial_completion (a t u : ℝ) :
    64 * t * (fivePartPolynomial a t u - t) =
      (1 - u) * (-fixedPointPolynomial a t * (1 - u) ^ 2 -
        3 * ((4 * t + 3) * u + 4 * t - 3) ^ 2) := by
  unfold fivePartPolynomial fixedPointPolynomial
  ring

/-- Formula (6.6), with its two genuine denominator hypotheses explicit. -/
theorem fivePartPolynomial_complete_square {a t u : ℝ} (ht : t ≠ 0) (hu : u ≠ 1) :
    (fivePartPolynomial a t u - t) / (1 - u) ^ 3 =
      -fixedPointPolynomial a t / (64 * t) -
        3 * t * (u / (1 - u) - (3 - 4 * t) / (8 * t)) ^ 2 := by
  have h1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  unfold fivePartPolynomial fixedPointPolynomial
  field_simp
  ring

theorem continuous_fivePartPolynomial (a t : ℝ) : Continuous (fivePartPolynomial a t) := by
  unfold fivePartPolynomial
  fun_prop

theorem polynomial_image_bddAbove (a t : ℝ) :
    BddAbove (fivePartPolynomial a t '' Set.Icc 0 1) := by
  exact (isCompact_Icc.image (continuous_fivePartPolynomial a t)).bddAbove

theorem fivePartPolynomial_le_maximum (a t : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    fivePartPolynomial a t u ≤ polynomialMaximum a t := by
  exact le_csSup (polynomial_image_bddAbove a t) (Set.mem_image_of_mem _ hu)

theorem polynomialMaximum_exists (a t : ℝ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, polynomialMaximum a t = fivePartPolynomial a t u := by
  exact isCompact_Icc.exists_sSup_image_eq
    ⟨0, by simp⟩ (continuous_fivePartPolynomial a t).continuousOn

theorem self_le_polynomialMaximum (a t : ℝ) : t ≤ polynomialMaximum a t := by
  simpa using fivePartPolynomial_le_maximum a t (u := 1) (by simp)

theorem polynomialMaximum_le {a t c : ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, fivePartPolynomial a t u ≤ c) :
    polynomialMaximum a t ≤ c := by
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, by simp⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact h u hu

theorem continuous_polynomialMaximum (a : ℝ) : Continuous (polynomialMaximum a) := by
  apply IsCompact.continuous_sSup isCompact_Icc
  change Continuous (fun x : ℝ × ℝ => fivePartPolynomial a x.1 x.2)
  unfold fivePartPolynomial
  fun_prop

theorem continuous_reducedFivePart (a : ℝ) : Continuous (reducedFivePart a) := by
  exact continuous_const.max (continuous_polynomialMaximum a)

theorem monotone_polynomialMaximum (a : ℝ) : Monotone (polynomialMaximum a) := by
  intro s t hst
  apply polynomialMaximum_le
  intro u hu
  have hp : 0 ≤ u ^ 3 := pow_nonneg hu.1 _
  have hm : 0 ≤ u ^ 3 * (t - s) := mul_nonneg hp (sub_nonneg.mpr hst)
  have hd := fivePartPolynomial_parameter_difference a s t u
  exact (by linarith : fivePartPolynomial a s u ≤ fivePartPolynomial a t u).trans
    (fivePartPolynomial_le_maximum a t hu)

theorem monotone_reducedFivePart (a : ℝ) : Monotone (reducedFivePart a) := by
  intro s t hst
  exact max_le_max le_rfl (monotone_polynomialMaximum a hst)

theorem self_le_reducedFivePart (a t : ℝ) : t ≤ reducedFivePart a t :=
  (self_le_polynomialMaximum a t).trans (le_max_right _ _)

theorem squareCenterWeight_mem {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    squareCenterWeight t ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd : 0 < 3 + 4 * t := by linarith
  constructor
  · exact div_pos (by linarith) hd
  · unfold squareCenterWeight
    exact (div_lt_one hd).mpr (by linarith)

theorem squareCenterWeight_square_vanishes {t : ℝ} (ht : 0 < t) :
    (4 * t + 3) * squareCenterWeight t + 4 * t - 3 = 0 := by
  have hd : 3 + 4 * t ≠ 0 := by linarith
  unfold squareCenterWeight
  field_simp
  ring

theorem fivePartPolynomial_le_self_of_fixedPoint_le {a t u : ℝ}
    (ha : a < 12) (ht : 0 < t) (hR : fixedPoint a ≤ t)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : fivePartPolynomial a t u ≤ t := by
  have hp : 0 ≤ fixedPointPolynomial a t := (fixedPoint_le_iff ha ht.le).mp hR
  have hterm : -fixedPointPolynomial a t * (1 - u) ^ 2 -
      3 * ((4 * t + 3) * u + 4 * t - 3) ^ 2 ≤ 0 := by
    have hm := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) (sq_nonneg (1 - u))
    nlinarith [sq_nonneg ((4 * t + 3) * u + 4 * t - 3)]
  have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.2) hterm
  rw [← fivePartPolynomial_completion] at hm
  nlinarith

theorem exists_fivePartPolynomial_gt_self {a t : ℝ} (ha : a < 1 / 2)
    (ht : 0 < t) (hR : t < fixedPoint a) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1, t < fivePartPolynomial a t u := by
  have ht' : t < 1 / 2 := hR.trans (fixedPoint_lt_half ha)
  have hu := squareCenterWeight_mem ht ht'
  refine ⟨squareCenterWeight t, hu, ?_⟩
  have hp : fixedPointPolynomial a t < 0 :=
    (lt_fixedPoint_iff (by linarith) ht.le).mp hR
  have hc := fivePartPolynomial_completion a t (squareCenterWeight t)
  rw [squareCenterWeight_square_vanishes ht] at hc
  have hs : 0 < (1 - squareCenterWeight t) ^ 2 := sq_pos_of_pos (by linarith [hu.2])
  have hm := mul_pos (by linarith [hu.2] : 0 < 1 - squareCenterWeight t)
    (mul_pos (neg_pos.mpr hp) hs)
  norm_num at hc
  nlinarith

theorem polynomialMaximum_eq_self {a t : ℝ} (ha : a < 12) (ht : 0 < t)
    (hR : fixedPoint a ≤ t) : polynomialMaximum a t = t := by
  apply le_antisymm _ (self_le_polynomialMaximum a t)
  exact polynomialMaximum_le fun _ hu ↦
    fivePartPolynomial_le_self_of_fixedPoint_le ha ht hR hu

theorem polynomialMaximum_gt_self_iff {a t : ℝ} (ha : a < 1 / 2) (ht : 0 < t) :
    t < polynomialMaximum a t ↔ t < fixedPoint a := by
  constructor
  · intro h
    by_contra hR
    rw [polynomialMaximum_eq_self (by linarith) ht (le_of_not_gt hR)] at h
    exact lt_irrefl _ h
  · intro hR
    obtain ⟨u, hu, h⟩ := exists_fivePartPolynomial_gt_self ha ht hR
    exact h.trans_le (fivePartPolynomial_le_maximum a t ⟨hu.1.le, hu.2.le⟩)

theorem reducedFivePart_eq_self {a t : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (ht : 0 < t) (hR : fixedPoint a ≤ t) : reducedFivePart a t = t := by
  unfold reducedFivePart
  rw [polynomialMaximum_eq_self (by linarith) ht hR]
  exact max_eq_right ((lt_fixedPoint ha0 ha).le.trans hR)

theorem reducedFivePart_gt_self_iff {a t : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (ht : 0 < t) : t < reducedFivePart a t ↔ t < fixedPoint a := by
  constructor
  · intro h
    by_contra hR
    rw [reducedFivePart_eq_self ha0 ha ht (le_of_not_gt hR)] at h
    exact lt_irrefl _ h
  · intro h
    exact ((polynomialMaximum_gt_self_iff ha ht).mpr h).trans_le (le_max_right _ _)

theorem intervalEndpoint_gt_fortyNine_hundredths : (49 : ℝ) / 100 < intervalEndpoint := by
  rw [← fixedPoint_base]
  apply (lt_fixedPoint_iff (by norm_num) (by norm_num)).mpr
  norm_num [fixedPointPolynomial]

theorem fixedPoint_lt_near_base {a : ℝ} (ha : a ≤ 4 / 9 + 1 / 1000000) :
    fixedPoint a < (499 : ℝ) / 1000 := by
  apply (fixedPoint_lt_iff (by linarith) (by norm_num)).mpr
  unfold fixedPointPolynomial
  nlinarith

/-- A uniform, explicit replacement for the compactness limit argument in
Lemma 6.3.  The small numerical neighborhood is deliberately not optimized. -/
theorem fivePartPolynomial_weight_bounds {a t u : ℝ}
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a ≤ 4 / 9 + 1 / 1000000)
    (ht0 : intervalEndpoint ≤ t) (ht1 : t ≤ fixedPoint a)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hP : t ≤ fivePartPolynomial a t u) :
    u ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 4) := by
  have ha12 : a < 12 := by linarith
  have htpos : 0 < t := intervalEndpoint_pos.trans_le ht0
  have htupper : t < (499 : ℝ) / 1000 := ht1.trans_lt (fixedPoint_lt_near_base ha1)
  have hdiff : 0 ≤ a - 4 / 9 := by linarith
  have hrho := intervalEndpoint_lt_half
  have hrho' := intervalEndpoint_gt_fortyNine_hundredths
  have hpoly : -fixedPointPolynomial a t ≤ 2 * (a - 4 / 9) := by
    have hcoef : 0 ≤ 16 * (t + intervalEndpoint) + 4 * (12 - a) := by
      linarith [intervalEndpoint_pos]
    have hm := mul_nonneg (sub_nonneg.mpr ht0) hcoef
    have hb := intervalEndpoint_equation
    have hd := mul_nonneg hdiff (le_of_lt (sub_pos.mpr hrho))
    unfold fixedPointPolynomial at *
    nlinarith
  have hpoly0 : 0 ≤ -fixedPointPolynomial a t := by
    rw [fixedPoint_factorization]
    have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht1)
      (le_of_lt (fixedPoint_factor_pos ha12 htpos.le))
    exact neg_nonneg.mpr hm
  let D : ℝ := (4 * t + 3) * u + 4 * t - 3
  have hcompletion : 64 * t * (fivePartPolynomial a t u - t) =
      (1 - u) * (-fixedPointPolynomial a t * (1 - u) ^ 2 - 3 * D ^ 2) :=
    fivePartPolynomial_completion a t u
  have hnonneg : 0 ≤ (1 - u) *
      (-fixedPointPolynomial a t * (1 - u) ^ 2 - 3 * D ^ 2) := by
    rw [← hcompletion]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hP)
  have hinner : 0 ≤ -fixedPointPolynomial a t * (1 - u) ^ 2 - 3 * D ^ 2 :=
    (mul_nonneg_iff_of_pos_left (sub_pos.mpr hu1)).mp hnonneg
  have hsq : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq hpoly0
  have hD : 3 * D ^ 2 ≤ (2 : ℝ) / 1000000 := by nlinarith
  constructor
  · by_contra h
    have hu : u ≤ (1 : ℝ) / 5 := le_of_not_gt h
    have hm' := mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ 4 * t + 3) (by linarith : u - 1 / 5 ≤ 0)
    have hlow : D < -(3 : ℝ) / 625 := by dsimp [D]; nlinarith
    nlinarith [sq_nonneg (D + 3 / 625)]
  · by_contra h
    have hu : (1 : ℝ) / 4 ≤ u := le_of_not_gt h
    have hm' := mul_nonneg
      (by linarith : 0 ≤ 4 * t + 3) (by linarith : 0 ≤ u - 1 / 4)
    have hupp : (1 : ℝ) / 5 < D := by dsimp [D]; nlinarith
    nlinarith [sq_nonneg (D - 1 / 5)]

theorem fivePartPolynomial_center_fixedPoint (a : ℝ) :
    fivePartPolynomial a (fixedPoint a) (squareCenterWeight (fixedPoint a)) =
      fixedPoint a := by
  have ht := fixedPoint_pos a
  have hc := fivePartPolynomial_completion a (fixedPoint a)
    (squareCenterWeight (fixedPoint a))
  rw [fixedPoint_equation, squareCenterWeight_square_vanishes ht] at hc
  norm_num at hc
  exact sub_eq_zero.mp (hc.resolve_left (ne_of_gt ht))

/-- At each parameter in the short interval, at least one maximizer has
weight in `(1/5, 1/4)`, including the fixed-point endpoint where `u=1` is
another maximizer. -/
theorem polynomialMaximum_has_controlled_maximizer {a t : ℝ}
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a ≤ 4 / 9 + 1 / 1000000)
    (ht0 : intervalEndpoint ≤ t) (ht1 : t ≤ fixedPoint a) :
    ∃ u ∈ Set.Ioo ((1 : ℝ) / 5) (1 / 4),
      polynomialMaximum a t = fivePartPolynomial a t u := by
  have ha : a < 1 / 2 := by linarith
  have ht : 0 < t := intervalEndpoint_pos.trans_le ht0
  by_cases hlt : t < fixedPoint a
  · obtain ⟨u, hu, heq⟩ := polynomialMaximum_exists a t
    have hgt := (polynomialMaximum_gt_self_iff ha ht).mpr hlt
    have hu1 : u < 1 := by
      by_contra h
      have he : u = 1 := le_antisymm hu.2 (le_of_not_gt h)
      rw [he, fivePartPolynomial_one] at heq
      linarith
    refine ⟨u, fivePartPolynomial_weight_bounds ha0 ha1 ht0 ht1 hu.1 hu1 ?_, heq⟩
    rw [← heq]
    exact hgt.le
  · have heqt : t = fixedPoint a := le_antisymm ht1 (le_of_not_gt hlt)
    subst t
    have hu := squareCenterWeight_mem (fixedPoint_pos a) (fixedPoint_lt_half ha)
    have heq := fivePartPolynomial_center_fixedPoint a
    refine ⟨squareCenterWeight (fixedPoint a),
      fivePartPolynomial_weight_bounds ha0 ha1 ht0 le_rfl hu.1.le hu.2 heq.ge, ?_⟩
    rw [polynomialMaximum_eq_self (by linarith) (fixedPoint_pos a) le_rfl, heq]

theorem reducedFivePart_eq_polynomialMaximum_near_base {a t : ℝ}
    (ha : a ≤ 4 / 9 + 1 / 1000000) (ht : intervalEndpoint ≤ t) :
    reducedFivePart a t = polynomialMaximum a t := by
  have hat : a ≤ t := by linarith [intervalEndpoint_gt_fortyNine_hundredths]
  exact max_eq_right (hat.trans (self_le_polynomialMaximum a t))

/-- The explicit slope bounds (6.9) on a uniform parameter neighborhood. -/
theorem polynomialMaximum_slope_bounds {a s t : ℝ}
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a ≤ 4 / 9 + 1 / 1000000)
    (hs : intervalEndpoint ≤ s) (hst : s < t) (ht : t ≤ fixedPoint a) :
    (t - s) / 125 ≤ polynomialMaximum a t - polynomialMaximum a s ∧
      polynomialMaximum a t - polynomialMaximum a s ≤ (t - s) / 64 := by
  obtain ⟨us, hus, heqs⟩ := polynomialMaximum_has_controlled_maximizer ha0 ha1 hs
    (hst.le.trans ht)
  obtain ⟨ut, hut, heqt⟩ := polynomialMaximum_has_controlled_maximizer ha0 ha1
    (hs.trans hst.le) ht
  have hus0 : 0 ≤ us := by linarith [hus.1]
  have hut0 : 0 ≤ ut := by linarith [hut.1]
  have husc : us ∈ Set.Icc (0 : ℝ) 1 := ⟨hus0, by linarith [hus.2]⟩
  have hutc : ut ∈ Set.Icc (0 : ℝ) 1 := ⟨hut0, by linarith [hut.2]⟩
  have hslow := fivePartPolynomial_le_maximum a t husc
  have htupp := fivePartPolynomial_le_maximum a s hutc
  have hds := fivePartPolynomial_parameter_difference a s t us
  have hdt := fivePartPolynomial_parameter_difference a s t ut
  have hs3 : (1 : ℝ) / 125 ≤ us ^ 3 := by
    calc
      (1 : ℝ) / 125 = ((1 : ℝ) / 5) ^ 3 := by norm_num
      _ ≤ us ^ 3 := by gcongr; exact hus.1.le
  have ht3 : ut ^ 3 ≤ (1 : ℝ) / 64 := by
    calc
      ut ^ 3 ≤ ((1 : ℝ) / 4) ^ 3 := by gcongr; exact hut.2.le
      _ = (1 : ℝ) / 64 := by norm_num
  have hmul1 := mul_le_mul_of_nonneg_right hs3 (sub_nonneg.mpr hst.le)
  have hmul2 := mul_le_mul_of_nonneg_right ht3 (sub_nonneg.mpr hst.le)
  constructor <;> nlinarith

theorem reducedFivePart_slope_bounds {a s t : ℝ}
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a ≤ 4 / 9 + 1 / 1000000)
    (hs : intervalEndpoint ≤ s) (hst : s < t) (ht : t ≤ fixedPoint a) :
    (t - s) / 125 ≤ reducedFivePart a t - reducedFivePart a s ∧
      reducedFivePart a t - reducedFivePart a s ≤ (t - s) / 64 := by
  rw [reducedFivePart_eq_polynomialMaximum_near_base ha1 hs,
    reducedFivePart_eq_polynomialMaximum_near_base ha1 (hs.trans hst.le)]
  exact polynomialMaximum_slope_bounds ha0 ha1 hs hst ht

end

end SingleSpectrum
