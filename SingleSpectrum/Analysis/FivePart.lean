/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.Simplex

/-! # The five-part variational operation

The third elementary symmetric polynomial is written as its ten monomials.
This is exactly the contribution of all triples meeting three distinct parts.
-/

@[expose] public section

namespace SingleSpectrum

open Set
open scoped BigOperators

def thirdElementary (x : Fin 5 → ℝ) : ℝ :=
  x 0 * x 1 * x 2 + x 0 * x 1 * x 3 + x 0 * x 1 * x 4 +
  x 0 * x 2 * x 3 + x 0 * x 2 * x 4 + x 0 * x 3 * x 4 +
  x 1 * x 2 * x 3 + x 1 * x 2 * x 4 + x 1 * x 3 * x 4 +
  x 2 * x 3 * x 4

def fivePartObjective (a x : Fin 5 → ℝ) : ℝ :=
  (∑ i, a i * x i ^ 3) + 6 * thirdElementary x

noncomputable def fivePart (a : Fin 5 → ℝ) : ℝ :=
  simplexMaximum (fivePartObjective a)

theorem continuous_fivePartObjective (a : Fin 5 → ℝ) :
    Continuous (fivePartObjective a) := by
  unfold fivePartObjective thirdElementary
  fun_prop

theorem fivePart_exists (a : Fin 5 → ℝ) :
    ∃ x ∈ probabilitySimplex (Fin 5), fivePartObjective a x = fivePart a :=
  simplexMaximum_exists (continuous_fivePartObjective a).continuousOn

theorem objective_le_fivePart (a : Fin 5 → ℝ) {x : Fin 5 → ℝ}
    (hx : x ∈ probabilitySimplex (Fin 5)) : fivePartObjective a x ≤ fivePart a :=
  le_simplexMaximum (continuous_fivePartObjective a).continuousOn hx

theorem continuous_fivePart : Continuous fivePart := by
  apply isCompact_probabilitySimplex.continuous_sSup
  unfold fivePartObjective thirdElementary
  fun_prop

theorem fivePart_mono {a b : Fin 5 → ℝ} (hab : ∀ i, a i ≤ b i) :
    fivePart a ≤ fivePart b := by
  apply simplexMaximum_mono (continuous_fivePartObjective b).continuousOn
  intro x hx
  unfold fivePartObjective
  have hs : (∑ i, a i * x i ^ 3) ≤ ∑ i, b i * x i ^ 3 := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hab i) (pow_nonneg (hx.1 i) 3)
  linarith

theorem fivePartObjective_single (a : Fin 5 → ℝ) (i : Fin 5) :
    fivePartObjective a (Pi.single i 1) = a i := by
  fin_cases i <;>
    norm_num [fivePartObjective, thirdElementary, Fin.sum_univ_succ, Pi.single_apply]

theorem le_fivePart (a : Fin 5 → ℝ) (i : Fin 5) : a i ≤ fivePart a := by
  rw [← fivePartObjective_single a i]
  exact objective_le_fivePart a (single_mem_probabilitySimplex i)

theorem fivePartObjective_sub (a b x : Fin 5 → ℝ) :
    fivePartObjective a x - fivePartObjective b x =
      ∑ i, (a i - b i) * x i ^ 3 := by
  simp only [fivePartObjective, sub_mul, Finset.sum_sub_distrib]
  ring

theorem fivePartObjective_sub_le {a b : Fin 5 → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hab : ∀ i, a i - b i ≤ ε)
    {x : Fin 5 → ℝ} (hx : x ∈ probabilitySimplex (Fin 5)) :
    fivePartObjective a x - fivePartObjective b x ≤ ε := by
  rw [fivePartObjective_sub]
  calc
    (∑ i, (a i - b i) * x i ^ 3) ≤ ∑ i, ε * x i ^ 3 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (hab i) (pow_nonneg (hx.1 i) 3)
    _ = ε * ∑ i, x i ^ 3 := by rw [Finset.mul_sum]
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (simplex_sum_cube_le_one hx) hε
    _ = ε := mul_one ε

/-- The quantitative continuity estimate (5.3), expressed coordinatewise. -/
theorem fivePart_abs_sub_le {a b : Fin 5 → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hab : ∀ i, |a i - b i| ≤ ε) :
    |fivePart a - fivePart b| ≤ ε := by
  obtain ⟨x, hx, hax⟩ := fivePart_exists a
  obtain ⟨y, hy, hby⟩ := fivePart_exists b
  have hx' := fivePartObjective_sub_le hε (fun i => (abs_le.mp (hab i)).2) hx
  have hy' := fivePartObjective_sub_le hε
    (a := b) (b := a) (fun i => by have := (abs_le.mp (hab i)).1; linarith) hy
  have hbx := objective_le_fivePart b hx
  have hay := objective_le_fivePart a hy
  rw [hax] at hx'
  rw [hby] at hy'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem uniform_five_mem_simplex :
    (fun _ : Fin 5 => (1 / 5 : ℝ)) ∈ probabilitySimplex (Fin 5) := by
  constructor
  · intro i; norm_num
  · norm_num

theorem fivePartObjective_uniform (a : Fin 5 → ℝ) :
    fivePartObjective a (fun _ => 1 / 5) = (∑ i, a i) / 125 + 12 / 25 := by
  unfold fivePartObjective thirdElementary
  simp only [← Finset.sum_mul]
  ring

theorem fivePart_ge_twelve_twentyfifths {a : Fin 5 → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (12 / 25 : ℝ) ≤ fivePart a := by
  have h := objective_le_fivePart a uniform_five_mem_simplex
  rw [fivePartObjective_uniform] at h
  have hs : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha i
  linarith

def fourEqualInputs (a t : ℝ) : Fin 5 → ℝ := ![a, a, a, a, t]

noncomputable def fivePartMap (a t : ℝ) : ℝ := fivePart (fourEqualInputs a t)

theorem continuous_fivePartMap (a : ℝ) : Continuous (fivePartMap a) := by
  exact continuous_fivePart.comp (by unfold fourEqualInputs; fun_prop)

theorem monotone_fivePartMap (a : ℝ) : Monotone (fivePartMap a) := by
  intro s t hst
  apply fivePart_mono
  intro i
  fin_cases i <;> simp [fourEqualInputs, hst]

theorem le_fivePartMap_left (a t : ℝ) : a ≤ fivePartMap a t := by
  simpa [fivePartMap, fourEqualInputs] using le_fivePart (fourEqualInputs a t) 0

theorem le_fivePartMap_right (a t : ℝ) : t ≤ fivePartMap a t := by
  simpa [fivePartMap, fourEqualInputs] using le_fivePart (fourEqualInputs a t) 4

end SingleSpectrum
