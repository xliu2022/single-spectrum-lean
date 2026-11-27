/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleHistory
public import SingleSpectrum.Probability.SequentialSpread

/-!
# The spread bound of the actual stopped process

The transition estimate for one specified new triple is `10⁸/N³`.
The adaptive one-element selection theorem and the quadratic time horizon
give the required `10⁸/N` spread bound before success conditioning.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem triangleHistory_spread {N : ℕ} (hN : 10000 ≤ N)
    (E : Finset (Finset (Fin N))) :
    ((triangleHistoryChain N).law (triangleRemovalSteps N)).event
      (fun ω => E ⊆ (triangleHistoryState (triangleRemovalSteps N) ω).edges) ≤
      (100000000/(N : ℝ))^E.card := by
  classical
  let selected : ℕ → TriangleHistory N → Finset (Finset (Fin N)) :=
    fun n ω => (triangleHistoryState n ω).edges
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 ≤ 100000000/(N : ℝ)^3 := by positivity
  have hbound := (triangleHistoryChain N).subset_event_le_pow selected hq
    (T := triangleRemovalSteps N) (by
      intro ω hω
      change (triangleHistoryState 0 ω).edges=∅
      rw [triangleHistory_initial_support ω hω,RGraph.empty_edges]) (by
      intro n hn ω ω' hω
      exact triangleKernel_adds_at_most_one (triangleHistory_step_support hn ω ω' hω)) (by
      intro n hn ω e he
      rw [triangleHistory_step_event hn ω (fun Q => e ∈ Q.edges)]
      exact triangleKernel_specified_new_edge hN
        (triangleRemovalDensity_bounds (by omega) hn.le) (triangleHistoryState n ω) e he)
    (triangleRemovalSteps N) le_rfl E
  apply hbound.trans
  apply pow_le_pow_left₀ (by positivity)
  have hT : (triangleRemovalSteps N : ℝ) ≤ (N : ℝ)^2 := by
    exact_mod_cast triangleRemovalSteps_le_sq N
  calc
    (triangleRemovalSteps N : ℝ)*(100000000/(N : ℝ)^3)=
        ((triangleRemovalSteps N : ℝ)*100000000)/(N : ℝ)^3 := by ring
    _ ≤ ((N : ℝ)^2*100000000)/(N : ℝ)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT (by norm_num)) (by positivity)
    _ = 100000000/(N : ℝ) := by field_simp [hN'.ne']

end SingleSpectrum
