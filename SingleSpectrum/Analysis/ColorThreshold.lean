/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.CrossingDensity

/-! # The strict nonconstant-color threshold

For `r ≥ 4` and `ℓ ≥ r`, the proportion of rainbow tuples among nonconstant
tuples on `ℓ` labels is smaller than the rainbow density on `ℓ + 1` labels.
The proof isolates the factor with index one in the descending-factorial
product. This supplies the strict scalar inequality used in Lemma 7.3.
-/

@[expose] public section

namespace SingleSpectrum
open Finset
open scoped BigOperators

noncomputable def nonconstantTupleThreshold (r ℓ : ℕ) : ℝ :=
  (ℓ.descFactorial r : ℝ) / ((ℓ : ℝ) ^ r - ℓ)

theorem nonconstantTuple_denominator_pos {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 < ℓ) :
    0 < (ℓ : ℝ) ^ r - ℓ := by
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hp := pow_lt_pow_right₀ hl (show 1 < r by omega)
  simpa only [pow_one, sub_pos] using hp

theorem nonconstantTupleThreshold_nonneg {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 < ℓ) :
    0 ≤ nonconstantTupleThreshold r ℓ :=
  div_nonneg (Nat.cast_nonneg _) (nonconstantTuple_denominator_pos hr hℓ).le

theorem nonconstantTupleThreshold_pos {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 1 < ℓ)
    (hrℓ : r ≤ ℓ) : 0 < nonconstantTupleThreshold r ℓ :=
  div_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hrℓ)
    (nonconstantTuple_denominator_pos hr hℓ)

theorem descFactorial_div_pow_eq_colorProduct {r ℓ : ℕ} (hℓ : 0 < ℓ) (hrℓ : r ≤ ℓ) :
    (ℓ.descFactorial r : ℝ) / (ℓ : ℝ) ^ r =
      ∏ i ∈ Finset.range r, (1 - (i : ℝ) / ℓ) := by
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range r, ((ℓ - i : ℕ) : ℝ) / ℓ := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hrℓ)]
      field_simp

/-- Replacing `ℓ` by `ℓ+1` increases every factor. The factor at index one
gives the additional exact multiplier `1 - ℓ⁻²`. -/
theorem colorProduct_le_one_sub_inv_sq_mul {r ℓ : ℕ}
    (hr : 2 ≤ r) (hℓ : 1 < ℓ) (hrℓ : r ≤ ℓ) :
    (∏ i ∈ Finset.range r, (1 - (i : ℝ) / ℓ)) ≤
      (1 - 1 / (ℓ : ℝ) ^ 2) *
        ∏ i ∈ Finset.range r, (1 - (i : ℝ) / ((ℓ : ℝ) + 1)) := by
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hl0 : (0 : ℝ) < ℓ := by linarith
  have hq0 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
  have hmem : 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hnonneg (i : ℕ) (hi : i ∈ (Finset.range r).erase 1) :
      0 ≤ 1 - (i : ℝ) / ℓ := by
    apply sub_nonneg.mpr
    apply (div_le_one hl0).mpr
    exact_mod_cast (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)).le.trans hrℓ
  have hle (i : ℕ) (_hi : i ∈ (Finset.range r).erase 1) :
      1 - (i : ℝ) / ℓ ≤ 1 - (i : ℝ) / ((ℓ : ℝ) + 1) := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) hl0 (by linarith)
  have hprod := Finset.prod_le_prod₀ hnonneg hle
  have hone : 0 ≤ 1 - 1 / (ℓ : ℝ) := by
    have := (div_le_one hl0).mpr hl.le
    linarith
  have hfactor : (1 - 1 / (ℓ : ℝ)) =
      (1 - 1 / (ℓ : ℝ) ^ 2) * (1 - 1 / ((ℓ : ℝ) + 1)) := by
    field_simp
    ring
  rw [← Finset.prod_erase_mul (Finset.range r) (fun i => 1 - (i : ℝ) / ℓ) hmem,
    ← Finset.prod_erase_mul (Finset.range r)
      (fun i => 1 - (i : ℝ) / ((ℓ : ℝ) + 1)) hmem]
  norm_num only [Nat.cast_one]
  calc
    _ ≤ (∏ i ∈ (Finset.range r).erase 1, (1 - (i : ℝ) / ((ℓ : ℝ) + 1))) *
        (1 - 1 / (ℓ : ℝ)) := mul_le_mul_of_nonneg_right hprod hone
    _ = _ := by rw [hfactor]; ring

theorem nonconstantTupleThreshold_lt_next_density {r ℓ : ℕ}
    (hr : 4 ≤ r) (hrℓ : r ≤ ℓ) :
    nonconstantTupleThreshold r ℓ <
      ((ℓ + 1).descFactorial r : ℝ) / ((ℓ + 1 : ℕ) : ℝ) ^ r := by
  have hℓ : 1 < ℓ := by omega
  have hl : (1 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hl0 : (0 : ℝ) < ℓ := by linarith
  have hq0 : (0 : ℝ) < (ℓ : ℝ) + 1 := by linarith
  have hp0 : (0 : ℝ) < (ℓ : ℝ) ^ r := pow_pos hl0 r
  let A := ∏ i ∈ Finset.range r, (1 - (i : ℝ) / ℓ)
  let B := ∏ i ∈ Finset.range r, (1 - (i : ℝ) / ((ℓ : ℝ) + 1))
  let d := 1 - (ℓ : ℝ) / (ℓ : ℝ) ^ r
  have hB : 0 < B := by
    apply Finset.prod_pos
    intro i hi
    apply sub_pos.mpr
    apply (div_lt_one hq0).mpr
    have hn : i < ℓ + 1 := by have := Finset.mem_range.mp hi; omega
    exact_mod_cast hn
  have hd : 0 < d := by
    apply sub_pos.mpr
    apply (div_lt_one hp0).mpr
    simpa only [pow_one] using pow_lt_pow_right₀ hl (show 1 < r by omega)
  have hsmall : (ℓ : ℝ) / (ℓ : ℝ) ^ r < 1 / (ℓ : ℝ) ^ 2 := by
    apply (div_lt_div_iff₀ hp0 (pow_pos hl0 2)).mpr
    simpa only [one_mul, ← pow_succ'] using
      pow_lt_pow_right₀ hl (show 3 < r by omega)
  have hstrict : 1 - 1 / (ℓ : ℝ) ^ 2 < d := by dsimp only [d]; linarith
  have hprod : A ≤ (1 - 1 / (ℓ : ℝ) ^ 2) * B :=
    colorProduct_le_one_sub_inv_sq_mul (by omega) hℓ hrℓ
  have hAB : A < d * B := hprod.trans_lt (mul_lt_mul_of_pos_right hstrict hB)
  have hτ : nonconstantTupleThreshold r ℓ = A / d := by
    dsimp only [nonconstantTupleThreshold, A, d]
    rw [← descFactorial_div_pow_eq_colorProduct (by omega) hrℓ]
    field_simp
  rw [hτ, descFactorial_div_pow_eq_colorProduct (by omega) (by omega : r ≤ ℓ + 1)]
  push_cast
  change A / d < B
  exact (div_lt_iff₀ hd).mpr (by simpa only [mul_comm] using hAB)

/-- The scalar comparison used for the paper's choice `q = r(r-1)+1`. -/
theorem nonconstantTupleThreshold_lt_crossingDensity {r : ℕ} (hr : 4 ≤ r) :
    nonconstantTupleThreshold r (r * (r - 1)) < crossingDensity r := by
  have hrl : r ≤ r * (r - 1) := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ r - 1 by omega)
  exact nonconstantTupleThreshold_lt_next_density hr hrl

end SingleSpectrum
