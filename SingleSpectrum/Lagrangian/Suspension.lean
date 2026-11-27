/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Suspension
public import SingleSpectrum.Lagrangian.Basic
public import Mathlib.Analysis.MeanInequalities

/-! # Exact Lagrangian scaling under suspension

The finite AM--GM bound is converted from real powers to natural powers.
The sharp lower bound uses an actual optimal base vector, gives the base
total mass `3 / (k + 3)`, and gives each anchor mass `1 / (k + 3)`.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

/-- The product of the coordinates of a probability vector is at most the
product at the uniform vector, with a natural-number exponent. -/
theorem simplex_prod_le_inv_card_pow {I : Type*} [Fintype I] [Nonempty I]
    {x : I → ℝ} (hx : x ∈ probabilitySimplex I) :
    (∏ i, x i) ≤ (1 / (Fintype.card I : ℝ)) ^ Fintype.card I := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ ∏ i, x i := Finset.prod_nonneg (fun i _ => hx.1 i)
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : I => (1 : ℝ)) x
    (by intros; norm_num) (by simpa using hn) (fun i _ => hx.1 i)
  have hm' : (∏ i, x i) ^ ((Fintype.card I : ℝ)⁻¹) ≤ 1 / (Fintype.card I : ℝ) := by
    simpa [hx.2] using hm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hm' (Fintype.card I)
  rwa [Real.rpow_inv_natCast_pow hp Fintype.card_ne_zero] at hpow

namespace RGraph

variable {V : Type*} [DecidableEq V]

theorem prod_suspensionEdge (k : ℕ) (e : Finset V) (x : V ⊕ Fin k → ℝ) :
    (∏ v ∈ suspensionEdge k e, x v) =
      (∏ v ∈ e, x (Sum.inl v)) * ∏ j, x (Sum.inr j) := by
  rw [suspensionEdge, Finset.prod_union (suspensionEdge_disjoint k e),
    Finset.prod_image Sum.inl_injective.injOn, Finset.prod_image Sum.inr_injective.injOn]

theorem polynomial_suspension (H : RGraph 3 V) (k : ℕ) (x : V ⊕ Fin k → ℝ) :
    (H.suspension k).polynomial x = ((k + 3).factorial : ℝ) / 6 *
      H.polynomial (fun v => x (Sum.inl v)) * ∏ j, x (Sum.inr j) := by
  unfold polynomial suspension
  dsimp only
  rw [Finset.sum_image (suspensionEdge_injective k).injOn]
  simp_rw [prod_suspensionEdge]
  rw [← Finset.sum_mul]
  norm_num
  ring

/-- The coefficient `9 r! / (2 r^r)` with `r = k + 3`. -/
noncomputable def suspensionFactor (k : ℕ) : ℝ :=
  9 * ((k + 3).factorial : ℝ) / (2 * ((k : ℝ) + 3) ^ (k + 3))

theorem suspensionFactor_pos (k : ℕ) : 0 < suspensionFactor k := by
  unfold suspensionFactor
  positivity

@[simp] theorem suspensionFactor_zero : suspensionFactor 0 = 1 := by
  norm_num [suspensionFactor]

theorem suspensionFactor_eq_product (k : ℕ) :
    suspensionFactor k = ((k + 3).factorial : ℝ) / 6 *
      (3 / ((k : ℝ) + 3)) ^ 3 * (1 / ((k : ℝ) + 3)) ^ k := by
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  unfold suspensionFactor
  simp only [div_pow, one_pow, pow_add]
  field_simp
  ring

theorem suspensionFactor_eq_amgm (k : ℕ) :
    suspensionFactor k = ((k + 3).factorial : ℝ) / 6 *
      (27 * (1 / ((k : ℝ) + 3)) ^ (k + 3)) := by
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  unfold suspensionFactor
  simp only [div_pow, one_pow]
  field_simp
  ring

/-- The sharp optimization of the total base mass and all anchor masses. -/
theorem suspension_mass_product_le (k : ℕ) {u : ℝ} {a : Fin k → ℝ}
    (hu : 0 ≤ u) (ha : ∀ j, 0 ≤ a j) (hs : u + ∑ j, a j = 1) :
    u ^ 3 * (∏ j, a j) ≤ 27 * (1 / ((k : ℝ) + 3)) ^ (k + 3) := by
  let y : Fin 3 ⊕ Fin k → ℝ := Sum.elim (fun _ => u / 3) a
  have hy : y ∈ probabilitySimplex (Fin 3 ⊕ Fin k) := by
    constructor
    · intro i
      cases i with
      | inl i => exact div_nonneg hu (by norm_num)
      | inr i => exact ha i
    · simp only [y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  have h := simplex_prod_le_inv_card_pow hy
  have hc : Fintype.card (Fin 3 ⊕ Fin k) = k + 3 := by simp [Nat.add_comm]
  rw [hc, Fintype.prod_sum_type] at h
  simp only [y, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at h
  nlinarith

variable [Fintype V]

theorem polynomial_suspension_le (H : RGraph 3 V) (k : ℕ)
    {x : V ⊕ Fin k → ℝ} (hx : x ∈ probabilitySimplex (V ⊕ Fin k)) :
    (H.suspension k).polynomial x ≤ suspensionFactor k * H.lagrangian := by
  let u : ℝ := ∑ v, x (Sum.inl v)
  let a : Fin k → ℝ := fun j => x (Sum.inr j)
  have hu : 0 ≤ u := Finset.sum_nonneg (fun v _ => hx.1 (Sum.inl v))
  have ha : ∀ j, 0 ≤ a j := fun j => hx.1 (Sum.inr j)
  have hs : u + ∑ j, a j = 1 := by simpa [Fintype.sum_sum_type] using hx.2
  have hmass := suspension_mass_product_le k hu ha hs
  have hbase := H.polynomial_le_mass_pow_lagrangian (by decide) (fun v => hx.1 (Sum.inl v))
  have hc : 0 ≤ ((k + 3).factorial : ℝ) / 6 := by positivity
  have hp : 0 ≤ ∏ j, a j := Finset.prod_nonneg (fun j _ => ha j)
  rw [polynomial_suspension]
  change ((k + 3).factorial : ℝ) / 6 * H.polynomial (fun v => x (Sum.inl v)) *
    (∏ j, a j) ≤ _
  calc
    _ ≤ ((k + 3).factorial : ℝ) / 6 * (u ^ 3 * H.lagrangian) * (∏ j, a j) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hc) hp
    _ = (((k + 3).factorial : ℝ) / 6 * H.lagrangian) * (u ^ 3 * ∏ j, a j) := by ring
    _ ≤ (((k + 3).factorial : ℝ) / 6 * H.lagrangian) *
        (27 * (1 / ((k : ℝ) + 3)) ^ (k + 3)) :=
      mul_le_mul_of_nonneg_left hmass (mul_nonneg hc H.lagrangian_nonneg)
    _ = suspensionFactor k * H.lagrangian := by rw [suspensionFactor_eq_amgm]; ring

theorem lagrangian_suspension_le (H : RGraph 3 V) (k : ℕ) :
    (H.suspension k).lagrangian ≤ suspensionFactor k * H.lagrangian := by
  cases isEmpty_or_nonempty (V ⊕ Fin k)
  · rw [lagrangian_of_isEmpty]
    exact mul_nonneg (suspensionFactor_pos k).le H.lagrangian_nonneg
  · exact (H.suspension k).lagrangian_le (fun _ hx => polynomial_suspension_le H k hx)

/-- The weighting attaining the sharp suspension multiplier. -/
noncomputable def suspensionWeight (k : ℕ) (x : V → ℝ) : V ⊕ Fin k → ℝ :=
  Sum.elim (fun v => 3 / ((k : ℝ) + 3) * x v) (fun _ => 1 / ((k : ℝ) + 3))

omit [DecidableEq V] in
theorem suspensionWeight_mem_simplex (k : ℕ) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : suspensionWeight k x ∈ probabilitySimplex (V ⊕ Fin k) := by
  have hn : (k : ℝ) + 3 ≠ 0 := by positivity
  constructor
  · intro v
    cases v with
    | inl v => exact mul_nonneg (by positivity) (hx.1 v)
    | inr v => dsimp [suspensionWeight]; positivity
  · rw [Fintype.sum_sum_type]
    simp only [suspensionWeight, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hx.2,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

omit [Fintype V] in
theorem polynomial_suspensionWeight (H : RGraph 3 V) (k : ℕ) (x : V → ℝ) :
    (H.suspension k).polynomial (suspensionWeight k x) = suspensionFactor k * H.polynomial x := by
  rw [polynomial_suspension]
  change ((k + 3).factorial : ℝ) / 6 *
    H.polynomial (fun v => 3 / ((k : ℝ) + 3) * x v) *
      (∏ _j : Fin k, 1 / ((k : ℝ) + 3)) = _
  rw [H.polynomial_mul]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [suspensionFactor_eq_product]
  ring

theorem suspensionFactor_mul_lagrangian_le (H : RGraph 3 V) (k : ℕ) :
    suspensionFactor k * H.lagrangian ≤ (H.suspension k).lagrangian := by
  cases isEmpty_or_nonempty V
  · simpa only [lagrangian_of_isEmpty H, mul_zero] using (H.suspension k).lagrangian_nonneg
  · obtain ⟨x, hx, hopt⟩ := H.exists_optimal
    have h := (H.suspension k).polynomial_le_lagrangian (suspensionWeight_mem_simplex k hx)
    rwa [polynomial_suspensionWeight, hopt] at h

/-- Equation (7.1), including the zero-anchor and empty-base cases. -/
theorem lagrangian_suspension (H : RGraph 3 V) (k : ℕ) :
    (H.suspension k).lagrangian = suspensionFactor k * H.lagrangian :=
  le_antisymm (lagrangian_suspension_le H k) (suspensionFactor_mul_lagrangian_le H k)

theorem lagrangian_suspension_explicit (H : RGraph 3 V) (k : ℕ) :
    (H.suspension k).lagrangian =
      (9 * ((k + 3).factorial : ℝ) / (2 * ((k + 3 : ℕ) : ℝ) ^ (k + 3))) * H.lagrangian := by
  rw [lagrangian_suspension]
  simp only [suspensionFactor, Nat.cast_add, Nat.cast_ofNat]

@[simp] theorem lagrangian_suspension_zero (H : RGraph 3 V) :
    (H.suspension 0).lagrangian = H.lagrangian := by simp [lagrangian_suspension]

end RGraph
end SingleSpectrum
