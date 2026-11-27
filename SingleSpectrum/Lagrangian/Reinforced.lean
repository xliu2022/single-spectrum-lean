/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Reinforced
public import SingleSpectrum.Analysis.UniformityTransfer
public import SingleSpectrum.Lagrangian.Sampling

/-! # Exact Lagrangian of the reinforced crossing construction -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {r n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem pushWeight_reinforcedColor_zero (x : V ⊕ Fin n → ℝ) :
    pushWeight reinforcedColor x 0 = ∑ v, x (Sum.inl v) := by
  unfold pushWeight
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [reinforcedColor]

omit [DecidableEq V] in
theorem pushWeight_reinforcedColor_succ (x : V ⊕ Fin n → ℝ) (i : Fin n) :
    pushWeight reinforcedColor x i.succ = x (Sum.inr i) := by
  unfold pushWeight
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  simp [reinforcedColor, Fin.succ_ne_zero, eq_comm]

theorem polynomial_reinforced (H : RGraph r V) (hr : 2 ≤ r) (x : V ⊕ Fin n → ℝ) :
    (reinforced H n).polynomial x = H.polynomial (fun v => x (Sum.inl v)) +
      (complete : RGraph r (Fin (n + 1))).polynomial (pushWeight reinforcedColor x) := by
  change (r.factorial : ℝ) * (∑ e ∈
    (H.map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin n)).edges ∪
      ((complete : RGraph r (Fin (n + 1))).samplePullback reinforcedColor).edges,
    ∏ v ∈ e, x v) = _
  rw [Finset.sum_union (reinforced_internal_crossing_disjoint H hr), mul_add]
  change (H.map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin n)).polynomial x +
    ((complete : RGraph r (Fin (n + 1))).samplePullback reinforcedColor).polynomial x = _
  rw [polynomial_map, polynomial_samplePullback]
  rfl

def reinforcedWeight (y : V → ℝ) (m : Fin (n + 1) → ℝ) : V ⊕ Fin n → ℝ :=
  Sum.elim (fun v => m 0 * y v) (fun i => m i.succ)

omit [DecidableEq V] in
theorem reinforcedWeight_mem_simplex {y : V → ℝ} {m : Fin (n + 1) → ℝ}
    (hy : y ∈ probabilitySimplex V) (hm : m ∈ probabilitySimplex (Fin (n + 1))) :
    reinforcedWeight y m ∈ probabilitySimplex (V ⊕ Fin n) := by
  constructor
  · intro v
    cases v with
    | inl v => exact mul_nonneg (hm.1 0) (hy.1 v)
    | inr i => exact hm.1 i.succ
  · rw [Fintype.sum_sum_type]
    change (∑ v, m 0 * y v) + (∑ i : Fin n, m i.succ) = 1
    rw [← Finset.mul_sum, hy.2, mul_one, ← Fin.sum_univ_succ]
    exact hm.2

omit [DecidableEq V] in
theorem pushWeight_reinforcedWeight {y : V → ℝ} (hy : ∑ v, y v = 1)
    (m : Fin (n + 1) → ℝ) : pushWeight reinforcedColor (reinforcedWeight y m) = m := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [pushWeight_reinforcedColor_zero]
    change (∑ v, m 0 * y v) = m 0
    rw [← Finset.mul_sum, hy, mul_one]
  · exact pushWeight_reinforcedColor_succ _ j

theorem lagrangian_reinforced [Nonempty V] (H : RGraph r V) (hr : 2 ≤ r) (n : ℕ) :
    (reinforced H n).lagrangian = reinforcedCompleteMaximum r n 1 H.lagrangian := by
  apply le_antisymm
  · apply (reinforced H n).lagrangian_le
    intro x hx
    rw [polynomial_reinforced H hr]
    have h := H.polynomial_le_mass_pow_lagrangian (by omega : 0 < r)
      (fun v => hx.1 (Sum.inl v))
    rw [← pushWeight_reinforcedColor_zero x] at h
    calc
      H.polynomial (fun v => x (Sum.inl v)) +
          (complete : RGraph r (Fin (n + 1))).polynomial (pushWeight reinforcedColor x) ≤
          reinforcedCompleteObjective r n 1 H.lagrangian (pushWeight reinforcedColor x) := by
        simp only [reinforcedCompleteObjective, one_mul]
        exact add_le_add (by simpa only [mul_comm] using h) le_rfl
      _ ≤ _ := objective_le_reinforcedCompleteMaximum _ _ _ _
        (pushWeight_mem_simplex reinforcedColor hx)
  · obtain ⟨y, hy, hopt⟩ := H.exists_optimal
    obtain ⟨m, hm, hmax⟩ := reinforcedCompleteMaximum_exists r n 1 H.lagrangian
    have hmass := pushWeight_reinforcedWeight hy.2 m
    have hpoly : (reinforced H n).polynomial (reinforcedWeight y m) =
        reinforcedCompleteObjective r n 1 H.lagrangian m := by
      rw [polynomial_reinforced H hr, hmass]
      change H.polynomial (fun v => m 0 * y v) + _ = _
      rw [H.polynomial_mul, hopt]
      simp only [reinforcedCompleteObjective, one_mul]
      ring
    rw [← hmax, ← hpoly]
    exact polynomial_le_lagrangian _ (reinforcedWeight_mem_simplex hy hm)

theorem lagrangian_reinforced_suspension [Nonempty V] (T : RGraph 3 V) (k n : ℕ) :
    (reinforced (T.suspension k) n).lagrangian =
      reinforcedCompleteMaximum (k + 3) n (suspensionFactor k) T.lagrangian := by
  rw [lagrangian_reinforced _ (by omega), lagrangian_suspension]
  unfold reinforcedCompleteMaximum
  congr 1
  funext x
  simp [reinforcedCompleteObjective]

end SingleSpectrum.RGraph
