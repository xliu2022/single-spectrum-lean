/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.TriangleDriftBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.Convert

/-! # Parameters for the finite triangle-removal process

The process stops after a fixed positive fraction of the quadratic number
of potential edges. All analytic constants are fixed, independent of `N`.
-/

@[expose] public section

namespace SingleSpectrum
open Filter
open scoped Topology

/-- Number of triangle-removal steps, rounded down. -/
def triangleRemovalSteps (N : ℕ) : ℕ := 33 * N * N / 200

/-- Deterministic graph-density target after `t` removals. -/
noncomputable def triangleRemovalDensity (N t : ℕ) : ℝ := 1 - 6 * (t : ℝ) / (N : ℝ) ^ 2

noncomputable def triangleTrackingTolerance : ℝ := 1 / 100000000

def triangleDriftConstant : ℝ := 1000000000

def triangleRareConstant : ℝ := 100000000

noncomputable def triangleNoiseScale : ℝ :=
  (1 / 100000000 : ℝ) / (4 * Real.exp 1000000000)

noncomputable def triangleChernoffParameter : ℝ :=
  triangleNoiseScale / (8 * 100000000)


@[simp] theorem triangleRemovalDensity_zero (N : ℕ) : triangleRemovalDensity N 0 = 1 := by
  simp [triangleRemovalDensity]

theorem triangleRemovalSteps_cast_le (N : ℕ) :
    (triangleRemovalSteps N : ℝ) ≤ 33 * (N : ℝ) ^ 2 / 200 := by
  calc
    _ ≤ (33 * (N : ℝ) * N) / 200 := by
      simpa only [triangleRemovalSteps, Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le (α := ℝ) (m := 33 * N * N) (n := 200))
    _ = _ := by ring

/-- Rounding down loses less than one selected triangle. -/
theorem triangleRemovalSteps_cast_lower (N : ℕ) :
    33 * (N : ℝ) ^ 2 / 200 - 1 ≤ (triangleRemovalSteps N : ℝ) := by
  have hNat : 33 * N * N < (triangleRemovalSteps N + 1) * 200 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 200)).mp
      (Nat.lt_succ_self (triangleRemovalSteps N))
  have hReal : 33 * (N : ℝ) * N < ((triangleRemovalSteps N : ℝ) + 1) * 200 := by
    exact_mod_cast hNat
  nlinarith

theorem triangleRemovalSteps_le_sq (N : ℕ) : triangleRemovalSteps N ≤ N ^ 2 := by
  have h := triangleRemovalSteps_cast_le N
  have hreal : (triangleRemovalSteps N : ℝ) ≤ (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (N : ℝ)]
  exact_mod_cast hreal

/-- The complete tracking horizon remains in the density window of the
scalar drift theorem. -/
theorem triangleRemovalDensity_bounds {N t : ℕ} (hN : 0 < N)
    (ht : t ≤ triangleRemovalSteps N) :
    (1 : ℝ) / 100 ≤ triangleRemovalDensity N t ∧ triangleRemovalDensity N t ≤ 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htR : (t : ℝ) ≤ 33 * (N : ℝ) ^ 2 / 200 :=
    (by exact_mod_cast ht : (t : ℝ) ≤ triangleRemovalSteps N).trans
      (triangleRemovalSteps_cast_le N)
  have hratio : 6 * (t : ℝ) / (N : ℝ) ^ 2 ≤ 99 / 100 := by
    apply (div_le_iff₀ (pow_pos hNr 2)).mpr
    nlinarith
  have hratio0 : 0 ≤ 6 * (t : ℝ) / (N : ℝ) ^ 2 := by positivity
  unfold triangleRemovalDensity
  constructor <;> linarith

theorem triangleRemovalDensity_step (N t : ℕ) :
    triangleRemovalDensity N (t + 1) = triangleRemovalDensity N t - 6 / (N : ℝ) ^ 2 := by
  simp only [triangleRemovalDensity, Nat.cast_add, Nat.cast_one]
  ring

theorem triangleRemovalDensity_target_decrement {N t : ℕ} (hN : 0 < N) :
    (N : ℝ) * (triangleRemovalDensity N t) ^ 2 -
      (N : ℝ) * (triangleRemovalDensity N (t + 1)) ^ 2 =
        12 * triangleRemovalDensity N t / (N : ℝ) - 36 / (N : ℝ) ^ 3 := by
  rw [triangleRemovalDensity_step]
  exact triangle_common_neighbor_target_decrement (by exact_mod_cast Nat.ne_of_gt hN)

theorem triangleRemovalDensity_edge_target {N t : ℕ} (hN : 0 < N) :
    ((N : ℝ) ^ 2 * triangleRemovalDensity N t - N) / 2 =
      ((N : ℝ) ^ 2 - N) / 2 - 3 * t := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  unfold triangleRemovalDensity
  field_simp [hNr]; ring

theorem triangleNoiseScale_pos : 0 < triangleNoiseScale := by
  unfold triangleNoiseScale
  positivity

theorem triangleNoiseScale_mul_exp :
    triangleNoiseScale * Real.exp 1000000000 = (1 : ℝ) / 400000000 := by
  unfold triangleNoiseScale
  field_simp [Real.exp_ne_zero]; ring

theorem triangleNoiseScale_le_one : triangleNoiseScale ≤ 1 := by
  have hexp : 1 ≤ Real.exp (1000000000 : ℝ) := by
    linarith [Real.add_one_le_exp (1000000000 : ℝ)]
  unfold triangleNoiseScale
  apply (div_le_iff₀ (mul_pos (by norm_num) (Real.exp_pos _))).mpr
  nlinarith

theorem triangleChernoffParameter_pos : 0 < triangleChernoffParameter := by
  exact div_pos triangleNoiseScale_pos (by norm_num)

theorem triangleChernoffParameter_le_one : triangleChernoffParameter ≤ 1 := by
  unfold triangleChernoffParameter
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 * 100000000)).mpr
  linarith [triangleNoiseScale_le_one]

theorem triangleChernoffParameter_le_quarter : triangleChernoffParameter ≤ (1 : ℝ) / 4 := by
  unfold triangleChernoffParameter
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8 * 100000000)).mpr
  linarith [triangleNoiseScale_le_one]

/-- Smallness condition for a centered increment whose uncentered size is at most two. -/
theorem triangleChernoffParameter_small : |triangleChernoffParameter| * (2 * 2) ≤ 1 := by
  rw [abs_of_pos triangleChernoffParameter_pos]
  linarith [triangleChernoffParameter_le_quarter]

/-- The selected exponential parameter leaves half of the linear exponent
available after paying the conditional quadratic moment bound. -/
theorem triangle_chernoff_exponent :
    -triangleChernoffParameter * triangleNoiseScale +
      4 * 100000000 * triangleChernoffParameter ^ 2 =
        -triangleNoiseScale ^ 2 / (16 * 100000000) := by
  unfold triangleChernoffParameter
  ring

theorem triangle_time_drift_scale_le {N t : ℕ} (hN : 0 < N)
    (ht : t ≤ triangleRemovalSteps N) :
    (t : ℝ) * (1000000000 / (N : ℝ) ^ 2) ≤ 1000000000 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have htR : (t : ℝ) ≤ (N : ℝ) ^ 2 := by
    exact_mod_cast ht.trans (triangleRemovalSteps_le_sq N)
  calc
    _ ≤ (N : ℝ) ^ 2 * (1000000000 / (N : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right htR (by positivity)
    _ = _ := by field_simp [ne_of_gt hNr]

/-- The deterministic tracking envelope is bounded by one expression
independent of the intermediate time. -/
theorem triangle_tracking_envelope_le {N t : ℕ} (hN : 0 < N)
    (ht : t ≤ triangleRemovalSteps N) :
    (2 + triangleNoiseScale * N +
        (1000000000 / (N : ℝ) ^ 2) * triangleRemovalSteps N) *
      Real.exp ((t : ℝ) * (1000000000 / (N : ℝ) ^ 2)) ≤
      (2 + triangleNoiseScale * N + 1000000000) * Real.exp 1000000000 := by
  have hT := triangle_time_drift_scale_le hN (le_refl (triangleRemovalSteps N))
  have ht' := triangle_time_drift_scale_le hN ht
  have hprefix : 2 + triangleNoiseScale * N +
      (1000000000 / (N : ℝ) ^ 2) * triangleRemovalSteps N ≤
        2 + triangleNoiseScale * N + 1000000000 := by
    nlinarith
  exact mul_le_mul hprefix (Real.exp_le_exp.mpr ht') (Real.exp_pos _).le
    (by have hη := triangleNoiseScale_pos; positivity)

/-- The fixed additive tracking cost is eventually absorbed by the linear
error budget. The noise term uses exactly one quarter of that budget. -/
theorem eventually_triangle_tracking_margin :
    ∀ᶠ N : ℕ in atTop,
      (2 + triangleNoiseScale * N + 1000000000) * Real.exp 1000000000 <
        (1 / 100000000 : ℝ) * N := by
  let D : ℝ := (2 + 1000000000) * Real.exp 1000000000
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (400000000 * D)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have hlarge : 400000000 * D < (N : ℝ) :=
    hN₀.trans_le (by exact_mod_cast hN)
  have hexpand : (2 + triangleNoiseScale * N + 1000000000) * Real.exp 1000000000 =
      D + (N : ℝ) / 400000000 := by
    calc
      _ = D + (triangleNoiseScale * Real.exp 1000000000) * N := by dsimp [D]; ring
      _ = _ := by rw [triangleNoiseScale_mul_exp]; ring
  rw [hexpand]
  have hNr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith

private theorem tendsto_nat_quartic_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => 4 * (N : ℝ) ^ 4 * Real.exp (-c * N)) atTop (𝓝 0) := by
  have hscale : Tendsto (fun N : ℕ => c * (N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).const_mul_atTop hc
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hscale
  have h' := h.const_mul (4 / c ^ 4)
  convert h' using 1
  · funext N
    dsimp only [Function.comp_apply]
    rw [neg_mul]
    field_simp [ne_of_gt hc]
  · simp

/-- The finite union bound over all tracked pairs and times tends to zero. -/
theorem tendsto_triangle_process_failure_bound :
    Tendsto (fun N : ℕ => 4 * (N : ℝ) ^ 4 *
      Real.exp (-triangleNoiseScale ^ 2 * N / (16 * 100000000))) atTop (𝓝 0) := by
  have hc : 0 < triangleNoiseScale ^ 2 / (16 * 100000000 : ℝ) := by
    have hη := triangleNoiseScale_pos
    positivity
  have h := tendsto_nat_quartic_mul_exp_neg hc
  convert h using 1
  funext N
  congr 1
  congr 1
  ring

theorem eventually_triangle_process_failure_bound :
    ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ^ 4 *
      Real.exp (-triangleNoiseScale ^ 2 * N / (16 * 100000000)) < (1 : ℝ) / 2 :=
  tendsto_triangle_process_failure_bound.eventually_lt_const (by norm_num)

/-- A single eventual threshold supplies all large-order requirements of
the stopped triangle-removal construction. -/
theorem eventually_triangle_process_parameters :
    ∀ᶠ N : ℕ in atTop, 10000 ≤ N ∧
      (2 + triangleNoiseScale * N + 1000000000) * Real.exp 1000000000 <
        (1 / 100000000 : ℝ) * N ∧
      4 * (N : ℝ) ^ 4 * Real.exp (-triangleNoiseScale ^ 2 * N / (16 * 100000000)) <
        (1 : ℝ) / 2 := by
  filter_upwards [eventually_ge_atTop 10000, eventually_triangle_tracking_margin,
    eventually_triangle_process_failure_bound] with N hN htrack htail
  exact ⟨hN, htrack, htail⟩

end SingleSpectrum
