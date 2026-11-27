/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.SparseConeBounds
public import SingleSpectrum.Lagrangian.Stationarity
public import SingleSpectrum.Lagrangian.Sparse
public import SingleSpectrum.Lagrangian.Codegree
public import SingleSpectrum.Lagrangian.Restriction

/-! # Maximizing the sparse-cone defect

This implements the variational contradiction from Liu--Mubayi, Section 3.3.
The square-mass constraint is avoided: universal polynomial bounds imply that
every positive global maximum of the defect already lies in the low-mass
region where the square root is differentiable.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset Set Filter
open scoped BigOperators Topology

variable {V : Type*} [Fintype V]

def squareMass (x : V → ℝ) : ℝ := ∑ v, (x v) ^ 2

theorem squareMass_nonneg (x : V → ℝ) : 0 ≤ squareMass x :=
  Finset.sum_nonneg (fun v _ => sq_nonneg (x v))

theorem squareMass_le_one {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    squareMass x ≤ 1 := by
  calc
    squareMass x ≤ ∑ v, x v := Finset.sum_le_sum fun v _ => by
      nlinarith [hx.1 v, simplex_le_one hx v]
    _ = 1 := hx.2

theorem squareMass_pos {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    0 < squareMass x := by
  have hp : ∃ v, 0 < x v := by
    by_contra h
    push Not at h
    have hz : ∀ v, x v = 0 := fun v => le_antisymm (h v) (hx.1 v)
    have hh := hx.2
    simp [hz] at hh
  obtain ⟨v, hv⟩ := hp
  have hle : (x v) ^ 2 ≤ squareMass x :=
    Finset.single_le_sum (fun w _ => sq_nonneg (x w)) (Finset.mem_univ v)
  exact (sq_pos_of_pos hv).trans_le hle

variable [DecidableEq V]

noncomputable def sparseDefect (H : RGraph 3 V) (x : V → ℝ) : ℝ :=
  H.polynomial x / 6 - sparseConeCore (squareMass x)

theorem continuous_sparseDefect (H : RGraph 3 V) : Continuous H.sparseDefect := by
  unfold sparseDefect squareMass polynomial sparseConeCore
  fun_prop

theorem Sparse.sparseDefect_nonpos_of_cutoff {H : RGraph 3 V} (hH : H.Sparse)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V)
    (hcut : sparseConeCutoff ≤ squareMass x) : H.sparseDefect x ≤ 0 := by
  unfold sparseDefect
  by_cases hhi : squareMass x ≤ 5 / 9
  · have hp := hH.polynomial_le_two_ninths hx
    have ht := one_twentyseventh_le_sparseConeCore hcut hhi
    linarith
  · have hp := H.polynomial_le_one_sub_sum_sq hx
    have ht := one_sub_div_six_le_sparseConeCore (le_of_not_ge hhi) (squareMass_le_one hx)
    change H.polynomial x ≤ 1 - squareMass x at hp
    linarith

theorem hasDerivAt_squareMass_transfer (x : V → ℝ) (u v : V) :
    HasDerivAt (fun t => squareMass (transferWeight x u v t))
      (2 * (x u - x v)) 0 := by
  let d : V → ℝ := fun z => (if z = u then 1 else 0) - (if z = v then 1 else 0)
  have hd (z : V) : HasDerivAt (fun t => transferWeight x u v t z) (d z) 0 := by
    simpa [transferWeight, d] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (d z)).const_add (x z)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun z _ => (hd z).pow 2)
  convert h using 1
  · rfl
  · simp [d, transferWeight, mul_sub, mul_ite, Finset.sum_sub_distrib]

theorem hasDerivAt_sparseDefect_transfer (H : RGraph 3 V) (x : V → ℝ) (u v : V)
    (hρ : squareMass x < 1) :
    HasDerivAt (fun t => H.sparseDefect (transferWeight x u v t))
      (H.vertexCoefficient x u - H.vertexCoefficient x v -
        2 * ((3 * Real.sqrt (1 - squareMass x) - 2) / 4) * (x u - x v)) 0 := by
  have hp := (H.hasDerivAt_polynomial_transfer x u v).div_const 6
  have hcore : HasDerivAt sparseConeCore
      ((3 * Real.sqrt (1 - squareMass x) - 2) / 4)
      (squareMass (transferWeight x u v 0)) := by
    simpa only [transferWeight_zero] using hasDerivAt_sparseConeCore hρ
  have hs := hcore.comp 0 (hasDerivAt_squareMass_transfer x u v)
  convert hp.sub hs using 1
  · rfl
  · norm_num
    ring

theorem sparseDefect_partial_eq {H : RGraph 3 V} {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V)
    (hmax : ∀ y ∈ probabilitySimplex V, H.sparseDefect y ≤ H.sparseDefect x)
    (hρ : squareMass x < 1) {u v : V} (hu : 0 < x u) (hv : 0 < x v) :
    H.vertexCoefficient x u -
        2 * ((3 * Real.sqrt (1 - squareMass x) - 2) / 4) * x u =
      H.vertexCoefficient x v -
        2 * ((3 * Real.sqrt (1 - squareMass x) - 2) / 4) * x v := by
  by_cases huv : u = v
  · rw [huv]
  have hlocal : IsLocalMax (fun t => H.sparseDefect (transferWeight x u v t)) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ),
      H.sparseDefect (transferWeight x u v t) ≤ H.sparseDefect (transferWeight x u v 0)
    filter_upwards [Ioo_mem_nhds (by linarith : -x u < 0) hv] with t ht
    rw [transferWeight_zero]
    exact hmax _ (transferWeight_mem_simplex hx huv ⟨ht.1.le, ht.2.le⟩)
  have h := hlocal.hasDerivAt_eq_zero (H.hasDerivAt_sparseDefect_transfer x u v hρ)
  linarith

theorem sparseDefect_vertexCoefficient {H : RGraph 3 V} {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V)
    (hmax : ∀ y ∈ probabilitySimplex V, H.sparseDefect y ≤ H.sparseDefect x)
    (hρ : squareMass x < 1) {u : V} (hu : 0 < x u) :
    H.vertexCoefficient x u = H.polynomial x / 2 -
      2 * ((3 * Real.sqrt (1 - squareMass x) - 2) / 4) * squareMass x +
      2 * ((3 * Real.sqrt (1 - squareMass x) - 2) / 4) * x u := by
  let B := (3 * Real.sqrt (1 - squareMass x) - 2) / 4
  have hterm (v : V) : x v * (H.vertexCoefficient x v - 2 * B * x v) =
      x v * (H.vertexCoefficient x u - 2 * B * x u) := by
    by_cases hv : x v = 0
    · simp [hv]
    · rw [sparseDefect_partial_eq hx hmax hρ
        (lt_of_le_of_ne (hx.1 v) (Ne.symm hv)) hu]
  have hs := H.sum_mul_vertexCoefficient x
  have hs' : (∑ v, x v * H.vertexCoefficient x v) = H.polynomial x / 2 := by
    norm_num [polynomial] at hs ⊢
    linarith
  have hsum : (∑ v, x v * (H.vertexCoefficient x v - 2 * B * x v)) =
      (∑ v, x v * H.vertexCoefficient x v) - 2 * B * squareMass x := by
    unfold squareMass
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp_rw [hterm] at hsum
  rw [← Finset.sum_mul, hx.2, one_mul, hs'] at hsum
  dsimp [B] at hsum
  linarith

theorem sparseDefect_nonpos_at_fullSupport_max
    {H : RGraph 3 V} (hS : H.Sparse) (hC : H.CodegreeLe 2)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) (hpos : ∀ v, 0 < x v)
    (hmax : ∀ y ∈ probabilitySimplex V, H.sparseDefect y ≤ H.sparseDefect x) :
    H.sparseDefect x ≤ 0 := by
  by_contra hbad
  have hbad' : 0 < H.sparseDefect x := lt_of_not_ge hbad
  have hcut : squareMass x < sparseConeCutoff := by
    by_contra h
    exact (not_lt_of_ge (hS.sparseDefect_nonpos_of_cutoff hx (le_of_not_gt h))) hbad'
  have hρ0 := squareMass_pos hx
  have hρ1 : squareMass x < 1 := by linarith [sparseConeCutoff_lt_five_ninths]
  let s := Real.sqrt (1 - squareMass x)
  let A := (1 - s) * (2 - s) / 2
  let B := (3 * s - 2) / 4
  let N : ℝ := Fintype.card V
  let L : ℝ := ∑ v, H.vertexCoefficient x v
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - squareMass x := Real.sq_sqrt (by linarith)
  have hs1 : s < 1 := by nlinarith
  have hslo : (1 + Real.sqrt 3) / 3 < s := by
    rw [← sqrt_one_sub_sparseConeCutoff]
    exact Real.sqrt_lt_sqrt (by linarith [sparseConeCutoff_lt_five_ninths]) (by linarith)
  have hcore : 3 * sparseConeCore (squareMass x) - 2 * B * squareMass x = A := by
    unfold sparseConeCore
    change 3 * ((1 - squareMass x) * (1 - s) / 2) - 2 * B * squareMass x = A
    have hr : squareMass x = 1 - s ^ 2 := by linarith
    rw [hr]
    dsimp [A, B]
    ring
  have hμ : A < H.polynomial x / 2 - 2 * B * squareMass x := by
    unfold sparseDefect at hbad'
    linarith
  have hlocal (v : V) : A + 2 * B * x v < H.vertexCoefficient x v := by
    have hv := sparseDefect_vertexCoefficient hx hmax hρ1 (hpos v)
    change H.vertexCoefficient x v = H.polynomial x / 2 - 2 * B * squareMass x + 2 * B * x v at hv
    linarith
  have hnonempty : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    have hh := hx.2
    simp at hh
  have : Nonempty V := hnonempty
  have hlower : N * A + 2 * B < L := by
    have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset V).Nonempty)
      (fun v _ => hlocal v)
    simpa [L, N, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2] using hh
  have hpolypos : 0 < H.polynomial x := by
    have hs01 : 0 ≤ sparseConeCore (squareMass x) := by
      unfold sparseConeCore
      exact div_nonneg (mul_nonneg (by linarith) (by change 0 ≤ 1 - s; linarith)) (by norm_num)
    unfold sparseDefect at hbad'
    linarith
  have he : H.edges.Nonempty := edges_nonempty_of_lagrangian_pos H
    (hpolypos.trans_le (H.polynomial_le_lagrangian hx))
  have hN : 3 ≤ Fintype.card V := by
    obtain ⟨e, he⟩ := he
    exact (H.uniform e he).symm.le.trans (Finset.card_le_univ e)
  let y := Real.sqrt (3 * N - 6)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = 3 * N - 6 := by
    apply Real.sq_sqrt
    dsimp [N]
    exact_mod_cast (show 0 ≤ 3 * (Fintype.card V : ℤ) - 6 by omega)
  have hcs := hS.sum_vertexCoefficient_sq_le hC (by omega : 2 ≤ Fintype.card V) x
  change L ^ 2 ≤ 3 * (N - 2) * squareMass x ^ 2 at hcs
  have hupper : L ≤ squareMass x * y := by
    apply le_of_sq_le_sq _ (mul_nonneg hρ0.le hy0)
    rw [mul_pow, hy2]
    nlinarith
  have hob := sparse_cone_low_rho_obstruction (y := y) hslo.le hs1
  change (1 - s ^ 2) * y < (y ^ 2 + 6) / 3 * A + 2 * B at hob
  rw [hy2] at hob
  have hr : 1 - s ^ 2 = squareMass x := by linarith
  rw [hr] at hob
  nlinarith

 /-- The defect cannot be positive anywhere: restrict a global maximizer to its
 positive support and apply the variational contradiction there. -/
theorem Sparse.sparseDefect_nonpos {H : RGraph 3 V} (hH : H.Sparse)
    (hC : H.CodegreeLe 2) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    H.sparseDefect x ≤ 0 := by
  obtain ⟨z, hz, hmax⟩ := isCompact_probabilitySimplex.exists_isMaxOn
    (show (probabilitySimplex V).Nonempty from ⟨x, hx⟩)
    H.continuous_sparseDefect.continuousOn
  have hm : ∀ y ∈ probabilitySimplex V, H.sparseDefect y ≤ H.sparseDefect z :=
    fun y hy => hmax hy
  have hmr := restrictProbability_maximizes H hz
    (fun p ρ => p / 6 - sparseConeCore ρ) hm
  have hn := sparseDefect_nonpos_at_fullSupport_max
    (hH.restrict (weightSupport z)) (hC.restrict (weightSupport z))
    (restrictProbability_mem_simplex hz) (restrictProbability_pos z) hmr
  have heq : (H.restrict (weightSupport z)).sparseDefect (restrictProbability z) =
      H.sparseDefect z := by
    unfold sparseDefect squareMass
    rw [polynomial_restrictProbability H hz, sum_sq_restrictProbability hz]
  rw [heq] at hn
  exact (hm x hx).trans hn

/-- Sharp square-mass control sufficient for the sparse-cone bound. -/
theorem Sparse.polynomial_div_six_le_sparseConeCore {H : RGraph 3 V}
    (hH : H.Sparse) (hC : H.CodegreeLe 2) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    H.polynomial x / 6 ≤ sparseConeCore (squareMass x) := by
  have h := hH.sparseDefect_nonpos hC hx
  unfold sparseDefect at h
  linarith

end SingleSpectrum.RGraph
