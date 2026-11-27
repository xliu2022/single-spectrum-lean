/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleHistorySuccess
public import SingleSpectrum.Construction.TriangleHistorySpread
public import SingleSpectrum.Construction.PartialSpreadFromSelection
public import SingleSpectrum.Construction.PartialSpreadRepair

/-!
# Dense partial spread systems and the sparse base

The stopped triangle-removal process, finite exponential-moment bound,
common-neighbor drift, and deterministic first-exit argument construct
the weak spread input. Conditioning on success costs only a factor of
two in the spread constant. Applying the already-proved finite repair
argument gives the sparse-base existence statement of Lemma 4.1.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph Filter

theorem exists_partialSpreadDistribution {N : ℕ} (hN : 10000 ≤ N)
    (hmargin : (2+triangleNoiseScale*(N : ℝ)+1000000000)*Real.exp 1000000000 <
      (1/100000000:ℝ)*(N : ℝ))
    (htail : 4*(N : ℝ)^4*Real.exp (-triangleNoiseScale^2*(N : ℝ)/(16*100000000)) < 1/2) :
    Nonempty (PartialSpreadDistribution 200000000 N) := by
  classical
  have h := exists_partialSpreadDistribution_of_conditioning
    ((triangleHistoryChain N).law (triangleRemovalSteps N))
    (triangleHistoryState (triangleRemovalSteps N)) (triangleSuccessfulHistories N)
    (K := 100000000) (by norm_num) (triangleSuccessfulHistories_probability hN hmargin htail)
    (by
      intro ω hω
      exact (mem_triangleSuccessfulHistories.mp hω).1)
    (by
      intro ω hω
      rw [(mem_triangleSuccessfulHistories.mp hω).2.1]
      exact triangleRemovalSteps_cast_lower N)
    (by intro E _; exact triangleHistory_spread hN E)
  simpa only [show (2:ℝ)*100000000=200000000 by norm_num] using h

/-- A proved construction of dense partial spread systems; no Steiner
existence theorem or quasirandom preservation axiom is assumed. -/
theorem partialSpreadExistence : PartialSpreadExistence := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp eventually_triangle_process_parameters
  refine ⟨200000000,by norm_num,N₀,?_⟩
  intro N hN
  obtain ⟨hlarge,hmargin,htail⟩ := hN₀ N hN
  exact exists_partialSpreadDistribution hlarge hmargin htail

/-- Lemma 4.1, obtained by actual finite sampling and repair. -/
theorem sparseBaseExistence : SparseBaseExistence :=
  sparseBaseExistence_of_partialSpread partialSpreadExistence

end SingleSpectrum
