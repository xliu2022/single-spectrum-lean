/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Suspension
public import SingleSpectrum.Lagrangian.Stationarity

/-! # Continuity and strict increase of the higher-uniformity transfer map

The symmetric crossing polynomial is the actual polynomial of a complete
uniform hypergraph. A largest coordinate can be moved to the reinforced part
at an optimum; this proves the two quantitative bounds in equation (7.7).
-/

@[expose] public section

namespace SingleSpectrum
open Finset Set
open scoped BigOperators

namespace RGraph

theorem complete_map_equiv {r : ℕ} {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) :
    (complete : RGraph r V).map e.toEmbedding = (complete : RGraph r W) := by
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    apply mem_complete.mpr
    rw [Finset.card_image_of_injective _ e.toEmbedding.injective]
    exact mem_complete.mp ht
  · intro hs
    refine mem_map.mpr ⟨s.image e.symm, ?_, ?_⟩
    · apply mem_complete.mpr
      rw [Finset.card_image_of_injective _ e.symm.injective]
      exact mem_complete.mp hs
    · simp [Finset.image_image]

theorem polynomial_complete_equiv {r : ℕ} {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (x : W → ℝ) :
    (complete : RGraph r V).polynomial (fun v => x (e v)) =
      (complete : RGraph r W).polynomial x := by
  have h := (complete : RGraph r V).polynomial_map e.toEmbedding x
  rw [complete_map_equiv] at h
  exact h.symm

end RGraph

def reinforcedCompleteObjective (r n : ℕ) (γ a : ℝ) (x : Fin (n + 1) → ℝ) : ℝ :=
  γ * a * (x 0) ^ r + (RGraph.complete : RGraph r (Fin (n + 1))).polynomial x

noncomputable def reinforcedCompleteMaximum (r n : ℕ) (γ a : ℝ) : ℝ :=
  simplexMaximum (reinforcedCompleteObjective r n γ a)

theorem continuous_reinforcedCompleteObjective (r n : ℕ) (γ a : ℝ) :
    Continuous (reinforcedCompleteObjective r n γ a) := by
  unfold reinforcedCompleteObjective RGraph.polynomial
  fun_prop

theorem reinforcedCompleteMaximum_exists (r n : ℕ) (γ a : ℝ) :
    ∃ x ∈ probabilitySimplex (Fin (n + 1)),
      reinforcedCompleteObjective r n γ a x = reinforcedCompleteMaximum r n γ a :=
  simplexMaximum_exists (continuous_reinforcedCompleteObjective r n γ a).continuousOn

theorem objective_le_reinforcedCompleteMaximum (r n : ℕ) (γ a : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ probabilitySimplex (Fin (n + 1))) :
    reinforcedCompleteObjective r n γ a x ≤ reinforcedCompleteMaximum r n γ a :=
  le_simplexMaximum (continuous_reinforcedCompleteObjective r n γ a).continuousOn hx

theorem continuous_reinforcedCompleteMaximum (r n : ℕ) (γ : ℝ) :
    Continuous (reinforcedCompleteMaximum r n γ) := by
  apply isCompact_probabilitySimplex.continuous_sSup
  unfold reinforcedCompleteObjective RGraph.polynomial
  fun_prop

/-- An optimal weighting can put a largest part first. -/
theorem reinforcedCompleteMaximum_exists_large_first (r n : ℕ) {γ a : ℝ}
    (ha : 0 ≤ γ * a) :
    ∃ x ∈ probabilitySimplex (Fin (n + 1)),
      reinforcedCompleteObjective r n γ a x = reinforcedCompleteMaximum r n γ a ∧
      1 / ((n : ℝ) + 1) ≤ x 0 := by
  obtain ⟨x, hx, hopt⟩ := reinforcedCompleteMaximum_exists r n γ a
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hsum : 1 ≤ ((n : ℝ) + 1) * x j := by
    have h := Finset.sum_le_sum (fun i hi => hj i hi)
    simpa [hx.2, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using h
  have hlarge : 1 / ((n : ℝ) + 1) ≤ x j := (div_le_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm] using hsum)
  let e := Equiv.swap (0 : Fin (n + 1)) j
  let y : Fin (n + 1) → ℝ := fun i => x (e i)
  have hy : y ∈ probabilitySimplex (Fin (n + 1)) := by
    refine ⟨fun i => hx.1 (e i), ?_⟩
    exact (Equiv.sum_comp e x).trans hx.2
  have hy0 : y 0 = x j := by simp [y, e]
  have hp := RGraph.polynomial_complete_equiv (r := r) e x
  have hpow : (x 0) ^ r ≤ (x j) ^ r := pow_le_pow_left₀ (hx.1 0) (hj 0 (Finset.mem_univ _)) r
  have hobj : reinforcedCompleteObjective r n γ a x ≤ reinforcedCompleteObjective r n γ a y := by
    unfold reinforcedCompleteObjective
    change γ * a * (x 0) ^ r + _ ≤ γ * a * (y 0) ^ r + _
    rw [hy0, hp]
    linarith [mul_le_mul_of_nonneg_left hpow ha]
  refine ⟨y, hy, le_antisymm (objective_le_reinforcedCompleteMaximum r n γ a hy)
    (hopt ▸ hobj), ?_⟩
  rwa [hy0]

theorem reinforcedCompleteMaximum_slope_bounds (r n : ℕ) {γ a b : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hab : a ≤ b) :
    γ * (1 / ((n : ℝ) + 1)) ^ r * (b - a) ≤
        reinforcedCompleteMaximum r n γ b - reinforcedCompleteMaximum r n γ a ∧
      reinforcedCompleteMaximum r n γ b - reinforcedCompleteMaximum r n γ a ≤ γ * (b - a) := by
  obtain ⟨x, hx, hax, hx0⟩ := reinforcedCompleteMaximum_exists_large_first r n (mul_nonneg hγ ha)
  obtain ⟨y, hy, hby⟩ := reinforcedCompleteMaximum_exists r n γ b
  have hbx := objective_le_reinforcedCompleteMaximum r n γ b hx
  have hay := objective_le_reinforcedCompleteMaximum r n γ a hy
  have hxpow : (1 / ((n : ℝ) + 1)) ^ r ≤ (x 0) ^ r :=
    pow_le_pow_left₀ (by positivity) hx0 r
  have hypow : (y 0) ^ r ≤ 1 := by
    simpa using pow_le_pow_left₀ (hy.1 0) (simplex_le_one hy 0) r
  have hδ : 0 ≤ γ * (b - a) := mul_nonneg hγ (sub_nonneg.mpr hab)
  have hl := mul_le_mul_of_nonneg_left hxpow hδ
  have hu := mul_le_mul_of_nonneg_left hypow hδ
  unfold reinforcedCompleteObjective at hax hby hbx hay
  constructor <;> nlinarith

theorem strictMonoOn_reinforcedCompleteMaximum (r n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (reinforcedCompleteMaximum r n γ) (Ici (0 : ℝ)) := by
  intro a ha b _ hab
  have hl := (reinforcedCompleteMaximum_slope_bounds r n hγ.le ha hab.le).1
  have hp : 0 < γ * (1 / ((n : ℝ) + 1)) ^ r * (b - a) := by positivity
  linarith

/-- The paper's `Ψᵣ`, with `q = r(r-1)+1` and the suspension coefficient. -/
noncomputable def transferMap (r : ℕ) (a : ℝ) : ℝ :=
  reinforcedCompleteMaximum r (r * (r - 1)) (RGraph.suspensionFactor (r - 3)) a

theorem continuous_transferMap (r : ℕ) : Continuous (transferMap r) :=
  continuous_reinforcedCompleteMaximum r (r * (r - 1)) _

theorem strictMonoOn_transferMap (r : ℕ) : StrictMonoOn (transferMap r) (Ici (0 : ℝ)) :=
  strictMonoOn_reinforcedCompleteMaximum r (r * (r - 1)) (RGraph.suspensionFactor_pos _)

theorem transferMap_slope_bounds (r : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    RGraph.suspensionFactor (r - 3) * (1 / (((r * (r - 1) : ℕ) : ℝ) + 1)) ^ r * (b - a) ≤
        transferMap r b - transferMap r a ∧
      transferMap r b - transferMap r a ≤ RGraph.suspensionFactor (r - 3) * (b - a) :=
  reinforcedCompleteMaximum_slope_bounds r (r * (r - 1))
    (RGraph.suspensionFactor_pos _).le ha hab

end SingleSpectrum
