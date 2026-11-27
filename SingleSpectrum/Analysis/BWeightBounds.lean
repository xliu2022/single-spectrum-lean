/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-! # Exact scalar estimates for the four-edge `B` bound

These are the weighted versions of the counting inequalities in Füredi,
Pikhurko and Simonovits (2003). The entire second neighborhood may be used:
its mass need only be at least the original lower bound. No asymptotic
error term or fractional splitting of vertices is required.
-/

@[expose] public section

namespace SingleSpectrum

/-- The three parts have masses `α`, `β`, `γ`; `δ` is the putative
Lagrangian above `4/9`. The lower bound on `αγ` comes from a link. -/
structure BWeightParameters (δ α β γ : ℝ) : Prop where
  density : 4 / 9 < δ
  first_nonneg : 0 ≤ α
  middle_nonneg : 0 ≤ β
  last_nonneg : 0 ≤ γ
  mass : α + β + γ = 1
  cross_lower : δ - α * (1 - α) ≤ α * γ

variable {δ α β γ : ℝ}

theorem BWeightParameters.first_pos (h : BWeightParameters δ α β γ) : 0 < α := by
  by_contra hn
  have hz : α = 0 := le_antisymm (le_of_not_gt hn) h.first_nonneg
  have hc := h.cross_lower
  rw [hz] at hc
  nlinarith [h.density]

theorem BWeightParameters.last_gt_third (h : BWeightParameters δ α β γ) :
    1 / 3 < γ := by
  by_contra hn
  have hg : γ ≤ 1 / 3 := le_of_not_gt hn
  have hprod := mul_le_mul_of_nonneg_left hg h.first_nonneg
  nlinarith [h.density, h.cross_lower, sq_nonneg (α - 2 / 3)]

theorem BWeightParameters.growth_pos (h : BWeightParameters δ α β γ) :
    0 < 2 * δ - 1 + γ ^ 2 := by
  have hg := h.last_gt_third
  nlinarith [h.density, sq_nonneg (γ - 1 / 3)]

theorem BWeightParameters.growth_ge (h : BWeightParameters δ α β γ) :
    2 * (δ - 4 / 9) < 2 * δ - 1 + γ ^ 2 := by
  have hg := h.last_gt_third
  nlinarith [sq_nonneg (γ - 1 / 3)]

theorem BWeightParameters.offset_neg (h : BWeightParameters δ α β γ) :
    -δ + α * (1 - α) + α * β < 0 := by
  have heq : α * β + α * γ = α * (1 - α) := by
    rw [← mul_add, show β + γ = 1 - α by linarith [h.mass]]
  nlinarith [h.density, h.cross_lower, sq_nonneg (α - 1 / 2)]

theorem BWeightParameters.initial_triangle_margin (h : BWeightParameters δ α β γ) :
    α * γ / 2 < δ - α * (1 - α) - α * β := by
  have heq : α * β + α * γ = α * (1 - α) := by
    rw [← mul_add, show β + γ = 1 - α by linarith [h.mass]]
  nlinarith [h.density, h.cross_lower, sq_nonneg (α - 1 / 2)]

theorem BWeightParameters.growth_identity (h : BWeightParameters δ α β γ) :
    -α * γ + (δ - α * (1 - α)) +
      (δ - α ^ 2 - 2 * β * γ - β ^ 2) - α * β = 2 * δ - 1 + γ ^ 2 := by
  have hb : β = 1 - α - γ := by linarith [h.mass]
  rw [hb]
  ring

/-- A nonextendible colored witness would contradict these exact weighted
link bounds. This is the final maximal-witness step, without finite-size
error terms. -/
theorem BWeightParameters.no_nonextension_bound (h : BWeightParameters δ α β γ)
    {t : ℝ} (ht : 0 ≤ t)
    (hcount : (t + 1) * (δ - α * (1 - α)) +
      t * (δ - α ^ 2 - 2 * β * γ - β ^ 2) - (t + 1) * α * β ≤ t * α * γ) : False := by
  have hid := congrArg (fun z : ℝ => t * z) h.growth_identity
  have hp := mul_nonneg ht h.growth_pos.le
  have hn := h.offset_neg
  nlinarith

/-- Every colored witness has bounded order, since a pair can lie in at most
`t+1` of its link graphs, counted with multiplicity. -/
theorem BWeightParameters.witness_order_bound (h : BWeightParameters δ α β γ)
    {t : ℝ}
    (hcount : (t + 1) * (δ - α * (1 - α)) +
      t * (δ - α ^ 2 - 2 * β * γ - β ^ 2) - (t + 1) * α * β ≤
        (t + 1) * α * γ) :
    t * (2 * δ - 1 + γ ^ 2) < α * γ := by
  have hid := congrArg (fun z : ℝ => t * z) h.growth_identity
  have hn := h.offset_neg
  nlinarith

end SingleSpectrum
