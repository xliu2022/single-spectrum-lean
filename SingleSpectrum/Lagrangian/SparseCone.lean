/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.SparseConeBounds
public import SingleSpectrum.Lagrangian.Cone
public import SingleSpectrum.Lagrangian.SparseConeDefect

/-! # Passing from the core inequality to the actual cone

An arbitrary cone weighting is normalized on its base. Homogeneity of the
base polynomial and the exact square-mass identity reduce the cone bound to
the scalar apex optimization. Zero total base mass is handled separately.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem cone_polynomial_le_of_core_bound (H : RGraph 3 V)
    (hcore : ∀ z ∈ probabilitySimplex V,
      H.polynomial z / 6 ≤ sparseConeCore (∑ v, (z v) ^ 2))
    {x : Option V → ℝ} (hx : x ∈ probabilitySimplex (Option V)) :
    H.cone.polynomial x ≤ 4 / 9 := by
  let b : ℝ := ∑ v, x (some v)
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun v _ => hx.1 (some v))
  have hab : x none = 1 - b := by
    have h := hx.2
    rw [Fintype.sum_option] at h
    dsimp only [b]
    linarith
  by_cases hb : b = 0
  · have hz : ∀ v, x (some v) = 0 := by
      have hsum : ∑ v, x (some v) = 0 := hb
      exact fun v => (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => hx.1 (some v))).mp hsum v (Finset.mem_univ _)
    rw [polynomial_cone_sum_squares]
    simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero, zero_sub]
    rw [H.polynomial_zero (by decide)]
    norm_num
  · have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
    let z : V → ℝ := fun v => x (some v) / b
    have hz : z ∈ probabilitySimplex V := by
      refine ⟨fun v => div_nonneg (hx.1 (some v)) hb0, ?_⟩
      dsimp only [z]
      rw [← Finset.sum_div]
      exact div_self hb
    have hbase : (fun v => x (some v)) = (fun v => b * z v) := by
      funext v
      dsimp only [z]
      field_simp
    have hpoly : H.polynomial (fun v => x (some v)) = b ^ 3 * H.polynomial z := by
      rw [hbase, H.polynomial_mul]
    have hsquares : (∑ v, (x (some v)) ^ 2) = b ^ 2 * ∑ v, (z v) ^ 2 := by
      calc
        _ = ∑ v, (b * z v) ^ 2 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [congrFun hbase v]
        _ = _ := by simp_rw [mul_pow]; rw [Finset.mul_sum]
    have hrho : (∑ v, (z v) ^ 2) ≤ 1 := by
      calc
        _ ≤ ∑ v, z v := Finset.sum_le_sum (fun v _ => by
          nlinarith [hz.1 v, simplex_le_one hz v])
        _ = 1 := hz.2
    have hobjective := cone_objective_le_of_core hb0 hrho (hcore z hz)
    have heq : H.cone.polynomial x =
        3 * (1 - b) * b ^ 2 * (1 - ∑ v, (z v) ^ 2) +
          6 * b ^ 3 * (H.polynomial z / 6) := by
      rw [polynomial_cone_sum_squares, hpoly, hsquares, hab]
      change b ^ 3 * H.polynomial z +
        3 * (1 - b) * (b ^ 2 - b ^ 2 * ∑ v, (z v) ^ 2) = _
      ring
    rwa [heq]

theorem cone_lagrangian_le_of_core_bound (H : RGraph 3 V)
    (hcore : ∀ z ∈ probabilitySimplex V,
      H.polynomial z / 6 ≤ sparseConeCore (∑ v, (z v) ^ 2)) :
    H.cone.lagrangian ≤ 4 / 9 :=
  H.cone.lagrangian_le (fun _ hx => cone_polynomial_le_of_core_bound H hcore hx)

/-- The sparse-cone polynomial bound, including arbitrary zero base coordinates. -/
theorem Sparse.cone_polynomial_le_four_ninths {H : RGraph 3 V} (hH : H.Sparse)
    (hc : H.CodegreeLe 2) {x : Option V → ℝ}
    (hx : x ∈ probabilitySimplex (Option V)) : H.cone.polynomial x ≤ 4 / 9 := by
  apply cone_polynomial_le_of_core_bound H (fun z hz => ?_) hx
  exact hH.polynomial_div_six_le_sparseConeCore hc hz

/-- Liu--Mubayi's sparse-cone theorem for the actual finite hypergraph construction. -/
theorem Sparse.cone_lagrangian_le_four_ninths {H : RGraph 3 V} (hH : H.Sparse)
    (hc : H.CodegreeLe 2) : H.cone.lagrangian ≤ 4 / 9 :=
  H.cone.lagrangian_le (fun _ hx => hH.cone_polynomial_le_four_ninths hc hx)

end SingleSpectrum.RGraph
