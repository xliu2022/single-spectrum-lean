/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleHistoryConcentration
public import SingleSpectrum.Construction.TriangleKernelDrift

/-!
# Positive probability of completing the triangle-removal horizon

This file applies the proved finite-kernel noise estimate and the actual
common-neighbor drift calculation. On every possible history with small
noise, deterministic first-exit tracking proves that every state remains
good. Thus the process really selects the entire prescribed number of
triples with probability at least one half.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem triangleHistory_good_of_small_noise {N : ℕ} (hN : 10000 ≤ N)
    (hmargin : (2+triangleNoiseScale*(N : ℝ)+1000000000)*Real.exp 1000000000 <
      (1/100000000:ℝ)*(N : ℝ)) {ω : TriangleHistory N}
    (hω : FiniteHistory.Compatible (triangleInitialLaw N) (triangleHistoryKernel N)
      (triangleRemovalSteps N) ω) (hnoise : ¬ TriangleNoiseFailure ω) :
    ∀ n, n ≤ triangleRemovalSteps N → TriangleStateGood n (triangleHistoryState n ω) := by
  classical
  have hNpos : 0 < N := by omega
  let : Nonempty (TrianglePair N) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by
    intro h
    have hv := congrArg Fin.val h
    norm_num at hv⟩⟩
  let target : ℕ → ℝ := fun n => (N : ℝ)*(triangleRemovalDensity N n)^2
  let f : ℕ → TrianglePair N → ℝ := fun n i =>
    FiniteHistory.trackingError (trianglePairObservable i) target n ω
  let noise : ℕ → TrianglePair N → ℝ := fun n i => triangleNoise i n ω
  let drift : ℕ → TrianglePair N → ℝ := fun n i =>
    FiniteHistory.trackingDrift (triangleHistoryKernel N) (trianglePairObservable i) target n ω
  let good : ℕ → Prop := fun n => TriangleStateGood n (triangleHistoryState n ω)
  apply finite_system_no_first_exit good f noise drift (A := 2)
    (M := triangleNoiseScale*(N : ℝ)) (b := 1000000000/(N : ℝ)^2)
    (R := (N : ℝ)/100000000) (by norm_num)
    (mul_nonneg triangleNoiseScale_pos.le (Nat.cast_nonneg _)) (by positivity)
  · intro i
    have hP0 : triangleHistoryState 0 ω=empty := by
      have h := FiniteLaw.pointMass_weight_ne_zero (empty : RGraph 3 (Fin N)) (ω 0) hω.1
      change ω 0=empty
      exact h
    change |triangleObservable i.val.1 i.val.2 (triangleHistoryState 0 ω)-
      (N : ℝ)*(triangleRemovalDensity N 0)^2| ≤ 2
    rw [hP0,triangleObservable,RGraph.unusedPairs_empty,
      RGraph.commonNeighborCount_complete i.property]
    simp only [Fintype.card_fin,triangleRemovalDensity,Nat.cast_zero,mul_zero,zero_div,
      sub_zero,one_pow,mul_one,Nat.cast_sub (show 2 ≤ N by omega),Nat.cast_ofNat]
    ring_nf
    norm_num
  · intro n hn i
    apply le_of_lt
    apply lt_of_not_ge
    intro h
    exact hnoise ⟨i,⟨n,by omega⟩,h⟩
  · intro n hn i
    exact FiniteHistory.trackingError_decomposition (triangleHistoryKernel N)
      (trianglePairObservable i) target hn ω
  · intro j hj hgood i
    let E := finiteErrorMax (f j)
    have hE0 : 0 ≤ E := finiteErrorMax_nonneg (f j)
    have hE1 : E ≤ (N : ℝ)/100000000 := by
      apply finiteErrorMax_le
      intro k
      exact hgood.2.2 k.val.1 k.val.2 k.property
    have herrors : ∀ u v : Fin N, u ≠ v →
        |((triangleHistoryState j ω).unusedPairs.commonNeighborCount u v : ℝ)-
          (N : ℝ)*(triangleRemovalDensity N j)^2| ≤ E := by
      intro u v huv
      exact abs_le_finiteErrorMax (f j) ⟨(u,v),huv⟩
    have hbound := triangleKernel_drift_bound hgood hN hj.le i.property ⟨hE0,hE1⟩ herrors
    have heq : drift j i=
        (triangleKernel j (triangleHistoryState j ω)).expect (triangleObservable i.val.1 i.val.2)-
          triangleObservable i.val.1 i.val.2 (triangleHistoryState j ω)-
          ((N : ℝ)*(triangleRemovalDensity N (j+1))^2-
            (N : ℝ)*(triangleRemovalDensity N j)^2) := by
      simp only [drift,FiniteHistory.trackingDrift,dite_eq_left hj,triangleHistoryKernel,
        trianglePairObservable,target,historyPrefix,Fin.val_last,
        triangleHistoryState,FiniteHistory.stateAt,min_eq_left hj.le]
    rw [heq]
    convert hbound using 1
    ring
  · intro n hn hpast herror
    refine ⟨triangleHistory_codegree hω hn,
      triangleHistory_card_of_good_prefix hN hω hn hpast,?_⟩
    intro u v huv
    exact (herror ⟨(u,v),huv⟩).le
  · have hbound := triangle_tracking_envelope_le hNpos (le_refl (triangleRemovalSteps N))
    apply hbound.trans_lt
    convert hmargin using 1
    ring

noncomputable def triangleSuccessfulHistories (N : ℕ) : Finset (TriangleHistory N) := by
  classical
  exact Finset.univ.filter (fun ω =>
    TriangleStateGood (triangleRemovalSteps N) (triangleHistoryState (triangleRemovalSteps N) ω))

@[simp] theorem mem_triangleSuccessfulHistories {N : ℕ} {ω : TriangleHistory N} :
    ω ∈ triangleSuccessfulHistories N ↔
      TriangleStateGood (triangleRemovalSteps N) (triangleHistoryState (triangleRemovalSteps N) ω) := by
  classical
  simp only [triangleSuccessfulHistories,Finset.mem_filter,Finset.mem_univ,true_and]

theorem triangleSuccessfulHistories_probability {N : ℕ} (hN : 10000 ≤ N)
    (hmargin : (2+triangleNoiseScale*(N : ℝ)+1000000000)*Real.exp 1000000000 <
      (1/100000000:ℝ)*(N : ℝ))
    (htail : 4*(N : ℝ)^4*Real.exp (-triangleNoiseScale^2*(N : ℝ)/(16*100000000)) < 1/2) :
    1/2 ≤ ((triangleHistoryChain N).law (triangleRemovalSteps N)).event
      (fun ω => ω ∈ triangleSuccessfulHistories N) := by
  classical
  let μ := (triangleHistoryChain N).law (triangleRemovalSteps N)
  have hbad : μ.event (fun ω => ω ∉ triangleSuccessfulHistories N) ≤ μ.event TriangleNoiseFailure := by
    apply μ.event_mono_of_support
    intro ω hω hbad
    by_contra hnoise
    apply hbad
    apply mem_triangleSuccessfulHistories.mpr
    exact triangleHistory_good_of_small_noise hN hmargin (triangleHistory_compatible ω hω)
      hnoise (triangleRemovalSteps N) le_rfl
  rw [μ.event_compl] at hbad
  have htail' := triangleNoise_failure_probability hN
  change μ.event TriangleNoiseFailure ≤ _ at htail'
  linarith

end SingleSpectrum
