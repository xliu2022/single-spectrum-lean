/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Support
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Stationarity at positive coordinates of an optimal weighting

The proof differentiates a real transfer of mass between two positive
coordinates and applies Fermat's theorem at an interior local maximum.
It applies to every optimal weighting, not just one of minimal support.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset Set Filter
open scoped Topology BigOperators

variable {r : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

def transferWeight (x : V → ℝ) (u v : V) (t : ℝ) (z : V) : ℝ :=
  x z + t * ((if z = u then 1 else 0) - (if z = v then 1 else 0))

omit [Fintype V] in
@[simp] theorem transferWeight_zero (x : V → ℝ) (u v : V) :
    transferWeight x u v 0 = x := by ext z; simp [transferWeight]

theorem transferWeight_mem_simplex {x : V → ℝ} (hx : x ∈ probabilitySimplex V)
    {u v : V} (huv : u ≠ v) {t : ℝ} (ht : -x u ≤ t ∧ t ≤ x v) :
    transferWeight x u v t ∈ probabilitySimplex V := by
  constructor
  · intro z
    by_cases hzu : z = u
    · subst z
      simp [transferWeight, huv]
      linarith [ht.1]
    · by_cases hzv : z = v
      · subst z
        simp [transferWeight, huv.symm]
        linarith [ht.2]
      · simpa [transferWeight, hzu, hzv] using hx.1 z
  · simp [transferWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hx.2]

omit [Fintype V] in
theorem hasDerivAt_polynomial_transfer (H : RGraph r V) (x : V → ℝ) (u v : V) :
    HasDerivAt (fun t => H.polynomial (transferWeight x u v t))
      ((r.factorial : ℝ) * (H.vertexCoefficient x u - H.vertexCoefficient x v)) 0 := by
  let d : V → ℝ := fun z => (if z = u then 1 else 0) - (if z = v then 1 else 0)
  have hd (z : V) : HasDerivAt (fun t => transferWeight x u v t z) (d z) 0 := by
    simpa [transferWeight, d] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (d z)).const_add (x z)
  have he (e : Finset V) :
      HasDerivAt (fun t => ∏ z ∈ e, transferWeight x u v t z)
        ((if u ∈ e then ∏ z ∈ e.erase u, x z else 0) -
         (if v ∈ e then ∏ z ∈ e.erase v, x z else 0)) 0 := by
    have h := HasDerivAt.fun_finsetProd (u := e) (fun z _ => hd z)
    simpa [d, transferWeight, smul_eq_mul, mul_sub, mul_ite,
      Finset.sum_sub_distrib] using h
  have h := (HasDerivAt.fun_sum (u := H.edges) (fun e _ => he e)).const_mul
    (r.factorial : ℝ)
  simpa only [polynomial, vertexCoefficient, Finset.sum_sub_distrib] using h

/-- Two positive coordinates have equal (unnormalized) partial derivatives. -/
theorem IsOptimal.vertexCoefficient_eq {H : RGraph r V} {x : V → ℝ}
    (hopt : H.IsOptimal x) {u v : V} (hu : 0 < x u) (hv : 0 < x v) :
    H.vertexCoefficient x u = H.vertexCoefficient x v := by
  by_cases huv : u = v
  · rw [huv]
  have hmax : IsLocalMax (fun t => H.polynomial (transferWeight x u v t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      H.polynomial (transferWeight x u v t) ≤ H.polynomial (transferWeight x u v 0)
    filter_upwards [Ioo_mem_nhds (by linarith : -x u < 0) hv] with t ht
    rw [transferWeight_zero, hopt.2]
    exact H.polynomial_le_lagrangian (transferWeight_mem_simplex hopt.1 huv ⟨ht.1.le, ht.2.le⟩)
  have heq := hmax.hasDerivAt_eq_zero (H.hasDerivAt_polynomial_transfer x u v)
  have hfact : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hfact)

theorem sum_mul_vertexCoefficient (H : RGraph r V) (x : V → ℝ) :
    (∑ v, x v * H.vertexCoefficient x v) =
      (r : ℝ) * ∑ e ∈ H.edges, ∏ v ∈ e, x v := by
  unfold vertexCoefficient
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ e ∈ H.edges, ∑ v, x v *
        (if v ∈ e then ∏ z ∈ e.erase v, x z else 0)) =
        ∑ e ∈ H.edges, ∑ v ∈ e, x v * ∏ z ∈ e.erase v, x z := by
      simp [mul_ite]
    _ = ∑ e ∈ H.edges, ∑ _v ∈ e, ∏ z ∈ e, x z := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro v hv
      exact Finset.mul_prod_erase e x hv
    _ = ∑ e ∈ H.edges, (r : ℝ) * ∏ z ∈ e, x z := by
      apply Finset.sum_congr rfl
      intro e he
      simp [H.uniform e he]
    _ = _ := rfl

/-- The common normalized partial derivative is `r * λ(H)` on the positive support. -/
theorem IsOptimal.factorial_mul_vertexCoefficient {H : RGraph r V} {x : V → ℝ}
    (hopt : H.IsOptimal x) {u : V} (hu : 0 < x u) :
    (r.factorial : ℝ) * H.vertexCoefficient x u = (r : ℝ) * H.lagrangian := by
  have heuler := H.sum_mul_vertexCoefficient x
  have hterm (v : V) : x v * H.vertexCoefficient x v = x v * H.vertexCoefficient x u := by
    by_cases hv : x v = 0
    · simp [hv]
    · rw [hopt.vertexCoefficient_eq (lt_of_le_of_ne (hopt.1.1 v) (Ne.symm hv)) hu]
  simp_rw [hterm] at heuler
  rw [← Finset.sum_mul, hopt.1.2, one_mul] at heuler
  rw [heuler, ← hopt.2]
  unfold polynomial
  ring

/-- A universal square-mass bound, stronger than `p_H(x) ≤ 1`.
It is used in the large-square-mass region of the sparse-cone estimate. -/
theorem polynomial_le_one_sub_sum_sq (H : RGraph (r + 2) V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ 1 - ∑ v, (x v) ^ 2 := by
  have hlink (v : V) : (H.linkAt v).polynomial x ≤ 1 - x v := by
    have h0 : 0 ≤ 1 - x v := sub_nonneg.mpr (simplex_le_one hx v)
    have h1 : 1 - x v ≤ 1 := by linarith [hx.1 v]
    calc
      (H.linkAt v).polynomial x ≤ (1 - x v) ^ (r + 1) := by
        simpa [hx.2] using H.polynomial_linkAt_le hx.1 v
      _ ≤ 1 - x v := by
        rw [pow_succ]
        exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
  rw [H.polynomial_eq_sum_links]
  calc
    (∑ v, x v * (H.linkAt v).polynomial x) ≤ ∑ v, x v * (1 - x v) :=
      Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hlink v) (hx.1 v))
    _ = 1 - ∑ v, (x v) ^ 2 := by
      simp_rw [mul_sub, mul_one, ← sq]
      rw [Finset.sum_sub_distrib, hx.2]

end SingleSpectrum.RGraph
