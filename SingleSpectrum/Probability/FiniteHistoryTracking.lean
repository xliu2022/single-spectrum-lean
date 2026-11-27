/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteHistoryConcentration
public import SingleSpectrum.Analysis.StoppedTracking

/-! # The exact telescoping decomposition of a tracked observable -/

@[expose] public section

namespace SingleSpectrum.FiniteHistory

open scoped BigOperators

variable {S : Type*} [Fintype S] {T : ℕ}

def stateAt (ω : FiniteHistory S T) (n : ℕ) : S := ω ⟨min n T,by omega⟩

omit [Fintype S] in
theorem stateAt_of_le (ω : FiniteHistory S T) {n : ℕ} (hn : n ≤ T) :
    stateAt ω n=ω ⟨n,by omega⟩ := by simp only [stateAt,min_eq_left hn]

variable (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S)

def trackingError (F : S → ℝ) (target : ℕ → ℝ) (n : ℕ) (ω : FiniteHistory S T) : ℝ :=
  F (stateAt ω n)-target n

def trackingDrift (F : S → ℝ) (target : ℕ → ℝ) (n : ℕ) (ω : FiniteHistory S T) : ℝ :=
  if hn : n < T then (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).expect F-
    F (stateAt ω n)-(target (n+1)-target n) else 0

theorem trackingError_step (F : S → ℝ) (target : ℕ → ℝ) {n : ℕ} (hn : n < T)
    (ω : FiniteHistory S T) :
    trackingError F target (n+1) ω=trackingError F target n ω+
      noiseTerm κ F n ω+trackingDrift κ F target n ω := by
  rw [trackingError,trackingError,trackingDrift,noiseTerm,dite_eq_left hn,dite_eq_left hn]
  rw [stateAt_of_le ω (by omega)]
  ring

/-- The stochastic error is exactly its initial value, accumulated
centered noise, and accumulated conditional drift error. -/
theorem trackingError_decomposition (F : S → ℝ) (target : ℕ → ℝ)
    {n : ℕ} (hn : n ≤ T) (ω : FiniteHistory S T) :
    trackingError F target n ω=trackingError F target 0 ω+noise κ F n ω+
      ∑ j ∈ Finset.range n, trackingDrift κ F target j ω := by
  induction n with
  | zero => simp only [noise_zero,Finset.range_zero,Finset.sum_empty,add_zero]
  | succ n ih =>
    rw [trackingError_step κ F target (by omega) ω,ih (by omega)]
    have hnoise : noise κ F (n+1) ω=noise κ F n ω+noiseTerm κ F n ω := by
      simp only [noise,Finset.sum_range_succ]
    rw [hnoise,Finset.sum_range_succ]
    ring

end SingleSpectrum.FiniteHistory
