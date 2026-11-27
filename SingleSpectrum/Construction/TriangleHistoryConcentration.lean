/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleHistory

/-! # Simultaneous common-neighbor noise bounds for the actual process -/

@[expose] public section

namespace SingleSpectrum

open RGraph

abbrev TrianglePair (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

def trianglePairObservable {N : ℕ} (i : TrianglePair N) : RGraph 3 (Fin N) → ℝ :=
  triangleObservable i.val.1 i.val.2

noncomputable def triangleNoise {N : ℕ} (i : TrianglePair N) (t : ℕ)
    (ω : TriangleHistory N) : ℝ :=
  FiniteHistory.noise (triangleHistoryKernel N) (trianglePairObservable i) t ω

def TriangleNoiseFailure {N : ℕ} (ω : TriangleHistory N) : Prop :=
  ∃ i : TrianglePair N, ∃ t : Fin (triangleRemovalSteps N+1),
    triangleNoiseScale*(N : ℝ) ≤ |triangleNoise i t.val ω|

theorem triangleNoise_failure_probability {N : ℕ} (hN : 10000 ≤ N) :
    ((triangleHistoryChain N).law (triangleRemovalSteps N)).event TriangleNoiseFailure ≤
      4*(N : ℝ)^4*Real.exp (-triangleNoiseScale^2*(N : ℝ)/(16*100000000)) := by
  classical
  have hNpos : 0 < N := by omega
  have hN' : (0:ℝ) < N := by exact_mod_cast hNpos
  have hraw := FiniteHistory.noise_union_bound (triangleInitialLaw N) (triangleHistoryKernel N)
    (trianglePairObservable (N := N)) (B := 2) (p := 100000000/(N : ℝ))
    (θ := triangleChernoffParameter) (a := triangleNoiseScale*(N : ℝ)) (by norm_num)
    (by positivity) triangleChernoffParameter_pos.le triangleChernoffParameter_small (by
      intro i j h P hP
      exact triangleKernel_jump_bound hP i.val.1 i.val.2) (by
      intro i j h
      exact triangleKernel_rare_bound hN (triangleRemovalDensity_bounds hNpos j.isLt.le)
        (h (Fin.last j.val)) i.val.1 i.val.2)
  change ((triangleHistoryChain N).law (triangleRemovalSteps N)).event TriangleNoiseFailure ≤
    (Fintype.card (TrianglePair N) : ℝ)*((triangleRemovalSteps N : ℝ)+1)*2*
      Real.exp (-triangleChernoffParameter*(triangleNoiseScale*(N : ℝ))+
        triangleChernoffParameter^2*(2^2*((triangleRemovalSteps N : ℝ)*(100000000/(N : ℝ))))) at hraw
  have hT : (triangleRemovalSteps N : ℝ) ≤ (N : ℝ)^2 := by
    exact_mod_cast triangleRemovalSteps_le_sq N
  have hvariance : (2:ℝ)^2*((triangleRemovalSteps N : ℝ)*(100000000/(N : ℝ))) ≤
      4*100000000*(N : ℝ) := by
    calc
      _ = (4*100000000/(N : ℝ))*(triangleRemovalSteps N : ℝ) := by ring
      _ ≤ (4*100000000/(N : ℝ))*(N : ℝ)^2 :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by field_simp [hN'.ne']
  have hexponent : -triangleChernoffParameter*(triangleNoiseScale*(N : ℝ))+
      triangleChernoffParameter^2*(2^2*((triangleRemovalSteps N : ℝ)*(100000000/(N : ℝ)))) ≤
      -triangleNoiseScale^2*(N : ℝ)/(16*100000000) := by
    calc
      _ ≤ -triangleChernoffParameter*(triangleNoiseScale*(N : ℝ))+
          triangleChernoffParameter^2*(4*100000000*(N : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hvariance (sq_nonneg _))
      _ = (-triangleChernoffParameter*triangleNoiseScale+
          4*100000000*triangleChernoffParameter^2)*(N : ℝ) := by ring
      _ = _ := by rw [triangle_chernoff_exponent]; ring
  have hI : (Fintype.card (TrianglePair N) : ℝ) ≤ (N : ℝ)^2 := by
    have hcard := Fintype.card_subtype_le (fun p : Fin N × Fin N => p.1 ≠ p.2)
    simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using
      (show (Fintype.card (TrianglePair N) : ℝ) ≤ Fintype.card (Fin N × Fin N) by exact_mod_cast hcard)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2 : (1:ℝ) ≤ (N : ℝ)^2 := by nlinarith
  have hT1 : (triangleRemovalSteps N : ℝ)+1 ≤ 2*(N : ℝ)^2 := by linarith
  have hcoeff : (Fintype.card (TrianglePair N) : ℝ)*((triangleRemovalSteps N : ℝ)+1)*2 ≤
      4*(N : ℝ)^4 := by
    calc
      _ ≤ ((N : ℝ)^2*(2*(N : ℝ)^2))*2 := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact mul_le_mul hI hT1 (by positivity) (sq_nonneg _)
      _ = _ := by ring
  exact hraw.trans (mul_le_mul hcoeff (Real.exp_le_exp.mpr hexponent)
    (Real.exp_pos _).le (by positivity))

end SingleSpectrum
