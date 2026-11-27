/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import SingleSpectrum.CommonTactics

/-! # Cubic approximation errors and spacing

This is the real-sequence part of Section 4.  The input is an explicit error
bound, so the result can be applied to the cone values without an asymptotic
notation layer. Indices use `n+1` to avoid artificial division-by-zero cases.
-/

@[expose] public section

namespace SingleSpectrum
open Filter
open scoped Topology

theorem scaled_cubic_error_tendsto {b : ℕ → ℝ} {c A C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      A / ((n : ℝ) + 1) ≤ b n - c ∧
      b n - c ≤ A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (b n - c)) atTop (𝓝 A) := by
  have hrecip : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : Tendsto (fun n : ℕ => A + C / ((n : ℝ) + 1) ^ 2) atTop (𝓝 A) := by
    simpa [div_pow, div_eq_mul_inv] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hrecip.pow 2)) :
        Tendsto (fun n : ℕ => A + C * (1 / ((n : ℝ) + 1)) ^ 2)
          atTop (𝓝 (A + C * 0 ^ 2)))
  apply tendsto_const_nhds.squeeze' hup
  · filter_upwards [h] with n hn
    have hp : 0 < (n : ℝ) + 1 := by positivity
    calc
      A = ((n : ℝ) + 1) * (A / ((n : ℝ) + 1)) := by field_simp
      _ ≤ ((n : ℝ) + 1) * (b n - c) := mul_le_mul_of_nonneg_left hn.1 hp.le
  · filter_upwards [h] with n hn
    have hp : 0 < (n : ℝ) + 1 := by positivity
    have hh := mul_le_mul_of_nonneg_left hn.2 hp.le
    have heq : ((n : ℝ) + 1) *
        (A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3) =
        A + C / ((n : ℝ) + 1) ^ 2 := by
      field_simp
    rwa [heq] at hh

theorem cubic_error_tendsto {b : ℕ → ℝ} {c A C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop,
      A / ((n : ℝ) + 1) ≤ b n - c ∧
      b n - c ≤ A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3) :
    Tendsto b atTop (𝓝 c) := by
  have hs := scaled_cubic_error_tendsto h
  have hrecip : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have heq : (fun n : ℕ => c +
      (((n : ℝ) + 1) * (b n - c)) * (1 / ((n : ℝ) + 1))) = b := by
    funext n
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have ht : Tendsto (fun n : ℕ => c +
      (((n : ℝ) + 1) * (b n - c)) * (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (c + A * 0)) := tendsto_const_nhds.add (hs.mul hrecip)
  simpa only [mul_zero, add_zero, heq] using ht

theorem cubic_error_spacing {b : ℕ → ℝ} {c A C : ℝ} (hA : A ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop,
      A / ((n : ℝ) + 1) ≤ b n - c ∧
      b n - c ≤ A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3) :
    Tendsto (fun n => (b (n + 1) - c) / (b n - c)) atTop (𝓝 1) := by
  let z : ℕ → ℝ := fun n => ((n : ℝ) + 1) * (b n - c)
  have hz : Tendsto z atTop (𝓝 A) := scaled_cubic_error_tendsto h
  have hz' := hz.comp (tendsto_add_atTop_nat 1)
  have hfrac : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2))
      atTop (𝓝 1) := by
    have ht := (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 1 = 2 by norm_num] using ht
  have heq : (fun n : ℕ => (z (n + 1) / z n) *
      (((n : ℝ) + 1) / ((n : ℝ) + 2))) =
      (fun n => (b (n + 1) - c) / (b n - c)) := by
    funext n
    have hp : (n : ℝ) + 1 ≠ 0 := by positivity
    have hp' : (n : ℝ) + 2 ≠ 0 := by positivity
    dsimp [z]
    push_cast
    field_simp
    ring
  have ht : Tendsto (fun n : ℕ => (z (n + 1) / z n) *
      (((n : ℝ) + 1) / ((n : ℝ) + 2))) atTop (𝓝 (A / A * 1)) :=
    (hz'.div hz hA).mul hfrac
  simpa only [div_self hA, one_mul, heq] using ht

/-- The cubic error is smaller than the gap between consecutive reciprocal terms. -/
theorem reciprocal_cubic_step {n : ℕ} {A C : ℝ}
    (hA : 0 < A) (hC : C ≤ A * ((n : ℝ) + 1)) :
    A / ((n : ℝ) + 2) + C / ((n : ℝ) + 2) ^ 3 <
      A / ((n : ℝ) + 1) := by
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  have hmul : C * ((n : ℝ) + 1) ≤ A * ((n : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) h1.le]
  apply (mul_lt_mul_iff_left₀ (mul_pos h1 (pow_pos h2 3))).mp
  field_simp
  nlinarith [mul_pos hA h1, mul_pos hA (sq_pos_of_pos h1)]

theorem cubic_error_eventually_strict_decrease {b : ℕ → ℝ} {c A C : ℝ}
    (hA : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop,
      A / ((n : ℝ) + 1) ≤ b n - c ∧
      b n - c ≤ A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3) :
    ∀ᶠ n in atTop, b (n + 1) < b n := by
  have hC : ∀ᶠ n : ℕ in atTop, C ≤ A * ((n : ℝ) + 1) := by
    have hlarge : ∀ᶠ n : ℕ in atTop, C / A ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
        (eventually_ge_atTop (C / A))
    filter_upwards [hlarge] with n hn
    have hh := (div_le_iff₀ hA).mp hn
    nlinarith
  have hnext := (tendsto_add_atTop_nat 1).eventually h
  filter_upwards [h, hnext, hC] with n hn hn' hCn
  have hupper : b (n + 1) - c ≤
      A / ((n : ℝ) + 2) + C / ((n : ℝ) + 2) ^ 3 := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 1 = 2 by norm_num] using hn'.2
  have hstep := reciprocal_cubic_step hA hCn
  linarith [hn.1]

end SingleSpectrum
