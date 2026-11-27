/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FivePart

/-! # The range of the five-part variational value -/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

theorem sum_cube_add_six_thirdElementary_le_one {x : Fin 5 → ℝ}
    (hx : x ∈ probabilitySimplex (Fin 5)) :
    (∑ i, x i ^ 3) + 6 * thirdElementary x ≤ 1 := by
  have hid : (∑ i, x i) ^ 3 = (∑ i, x i ^ 3) + 6 * thirdElementary x +
      3 * ∑ i, x i ^ 2 * ((∑ j, x j) - x i) := by
    simp [Fin.sum_univ_succ,thirdElementary]
    ring
  have hnonneg : 0 ≤ ∑ i, x i ^ 2 * (1 - x i) := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (simplex_le_one hx i))
  rw [hx.2] at hid
  nlinarith

/-- When all five inputs are below one, the variational value is below one. -/
theorem fivePart_lt_one {a : Fin 5 → ℝ} (ha : ∀ i, a i < 1) : fivePart a < 1 := by
  obtain ⟨x,hx,hmax⟩ := fivePart_exists a
  have hpositive : ∃ i, 0 < x i := by
    by_contra h
    push Not at h
    have hz : ∀ i, x i = 0 := fun i => le_antisymm (h i) (hx.1 i)
    have hs := hx.2
    simp [hz] at hs
  obtain ⟨i,hi⟩ := hpositive
  have hsum : (∑ j, a j * x j ^ 3) < ∑ j, x j ^ 3 := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_of_le_one_left (pow_nonneg (hx.1 j) _) (ha j).le
    · refine ⟨i,Finset.mem_univ _,?_⟩
      nlinarith [pow_pos hi 3,ha i]
  have hbound := sum_cube_add_six_thirdElementary_le_one hx
  rw [← hmax]
  unfold fivePartObjective
  linarith

end SingleSpectrum
