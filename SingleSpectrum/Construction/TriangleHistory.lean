/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleKernelBounds
public import SingleSpectrum.Probability.FiniteHistoryTracking

/-! # The finite history law of the stopped triangle-removal process -/

@[expose] public section

namespace SingleSpectrum

open RGraph

abbrev TriangleHistory (N : ℕ) :=
  FiniteHistory (RGraph 3 (Fin N)) (triangleRemovalSteps N)

noncomputable def triangleInitialLaw (N : ℕ) : FiniteLaw (RGraph 3 (Fin N)) :=
  FiniteLaw.pointMass empty

noncomputable def triangleHistoryKernel (N : ℕ) (j : Fin (triangleRemovalSteps N))
    (h : Fin (j.val+1) → RGraph 3 (Fin N)) : FiniteLaw (RGraph 3 (Fin N)) :=
  triangleKernel j.val (h (Fin.last j.val))

noncomputable def triangleHistoryChain (N : ℕ) :
    FiniteChain (fun _ => TriangleHistory N) :=
  FiniteHistory.chain (triangleInitialLaw N) (triangleHistoryKernel N)

def triangleHistoryState {N : ℕ} (n : ℕ) (ω : TriangleHistory N) : RGraph 3 (Fin N) :=
  FiniteHistory.stateAt ω n

theorem triangleHistory_initial_support {N : ℕ} (ω : TriangleHistory N)
    (hω : (triangleHistoryChain N).initial.weight ω ≠ 0) : triangleHistoryState 0 ω=empty := by
  obtain ⟨P,hP,rfl⟩ := FiniteLaw.map_weight_ne_zero (triangleInitialLaw N)
    (fun P => fun _ => P) ω hω
  have heq := FiniteLaw.pointMass_weight_ne_zero (empty : RGraph 3 (Fin N)) P hP
  exact heq

theorem triangleHistory_step_support {N n : ℕ} (hn : n < triangleRemovalSteps N)
    (ω ω' : TriangleHistory N) (hω : ((triangleHistoryChain N).step n ω).weight ω' ≠ 0) :
    (triangleKernel n (triangleHistoryState n ω)).weight (triangleHistoryState (n+1) ω') ≠ 0 := by
  obtain ⟨P,hP,rfl⟩ := FiniteHistory.step_support (triangleInitialLaw N)
    (triangleHistoryKernel N) hn ω ω' hω
  simpa only [triangleHistoryState,FiniteHistory.stateAt,min_eq_left hn.le,
    min_eq_left (show n+1 ≤ triangleRemovalSteps N by omega),Function.update_self,
    triangleHistoryKernel,historyPrefix,Fin.val_last] using hP

theorem triangleHistory_step_event {N n : ℕ} (hn : n < triangleRemovalSteps N)
    (ω : TriangleHistory N) (P : RGraph 3 (Fin N) → Prop) :
    ((triangleHistoryChain N).step n ω).event (fun ω' => P (triangleHistoryState (n+1) ω'))=
      (triangleKernel n (triangleHistoryState n ω)).event P := by
  classical
  have h := FiniteHistory.step_expect_next (triangleInitialLaw N) (triangleHistoryKernel N)
    hn ω (fun Q => if P Q then (1:ℝ) else 0)
  simpa only [triangleHistoryChain,triangleHistoryState,FiniteHistory.stateAt,
    min_eq_left hn.le,min_eq_left (show n+1 ≤ triangleRemovalSteps N by omega),
    triangleHistoryKernel,historyPrefix,Fin.val_last,FiniteLaw.expect_indicator] using h

theorem triangleHistory_compatible {N : ℕ} (ω : TriangleHistory N)
    (hω : ((triangleHistoryChain N).law (triangleRemovalSteps N)).weight ω ≠ 0) :
    FiniteHistory.Compatible (triangleInitialLaw N) (triangleHistoryKernel N)
      (triangleRemovalSteps N) ω :=
  FiniteHistory.compatible_of_weight_ne_zero (triangleInitialLaw N) (triangleHistoryKernel N)
    le_rfl ω hω

theorem triangleHistory_codegree {N : ℕ} {ω : TriangleHistory N}
    (hω : FiniteHistory.Compatible (triangleInitialLaw N) (triangleHistoryKernel N)
      (triangleRemovalSteps N) ω) {n : ℕ} (hn : n ≤ triangleRemovalSteps N) :
    (triangleHistoryState n ω).CodegreeLe 1 := by
  have h := FiniteHistory.Compatible.invariant (triangleInitialLaw N)
    (triangleHistoryKernel N) hω (fun _ P => P.CodegreeLe 1) (by
      intro P hP
      have heq := FiniteLaw.pointMass_weight_ne_zero (empty : RGraph 3 (Fin N)) P hP
      subst P
      exact RGraph.empty_codegree_le 1) (by
      intro j h hh P hP
      exact triangleKernel_preserves_codegree hh hP)
    ⟨n,by omega⟩ hn
  simpa only [triangleHistoryState,FiniteHistory.stateAt,min_eq_left hn] using h

theorem triangleHistory_card_of_good_prefix {N : ℕ} (hN : 10000 ≤ N)
    {ω : TriangleHistory N}
    (hω : FiniteHistory.Compatible (triangleInitialLaw N) (triangleHistoryKernel N)
      (triangleRemovalSteps N) ω) {n : ℕ} (hn : n ≤ triangleRemovalSteps N)
    (hgood : ∀ j, j < n → TriangleStateGood j (triangleHistoryState j ω)) :
    (triangleHistoryState n ω).edges.card=n := by
  cases n with
  | zero =>
    have hP := FiniteLaw.pointMass_weight_ne_zero (empty : RGraph 3 (Fin N)) (ω 0) hω.1
    change (ω 0).edges.card=0
    rw [hP,RGraph.empty_edges,Finset.card_empty]
  | succ n =>
    have hnt : n < triangleRemovalSteps N := by omega
    have hprev := hgood n (by omega)
    have hnext := hω.2 ⟨n,hnt⟩ hnt
    have hnext' : (triangleKernel n (triangleHistoryState n ω)).weight
        (triangleHistoryState (n+1) ω) ≠ 0 := by
      simpa only [triangleHistoryKernel,historyPrefix,Fin.val_last,triangleHistoryState,
        FiniteHistory.stateAt,min_eq_left hnt.le,min_eq_left hn,Fin.succ_mk] using hnext
    exact triangleKernel_card_of_good hprev
      (hprev.available_nonempty hN (triangleRemovalDensity_bounds (by omega) hnt.le)) hnext'

end SingleSpectrum
