/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.PartialSpread
public import SingleSpectrum.Construction.SpreadTripleRepair
public import SingleSpectrum.Construction.SparseSequence

/-!
# Lemma 4.1 from dense spread partial systems

The finite probability argument needs less than a full Steiner system.
Two samples with `33 N²/200 - 1` edges, followed by a total repair cost of
at most `N²/64`, still have more than `5 N²/16` edges for `N ≥ 64`.
No padding, pair coverage, or congruence restriction is used here.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph Filter

theorem partial_spread_edge_margin {N : ℕ} (hN : 64 ≤ N) :
    5*(N : ℝ)^2/16 ≤ 2*(33*(N : ℝ)^2/200-1) - (N : ℝ)^2/64 := by
  have hN' : (64 : ℝ) ≤ N := by exact_mod_cast hN
  nlinarith [sq_nonneg ((N : ℝ)-64)]

theorem PartialSpreadDistribution.exists_sparseBaseWitness {K : ℝ} {N : ℕ}
    (D : PartialSpreadDistribution K N) (hK : 0 < K) (hN : 64 ≤ N)
    (hlarge : 128*(K^2+localRecordConstant (2*K)) < (N : ℝ)) :
    ∃ Q : RGraph 3 (Fin N), SparseBaseWitness (mediumSparsityDelta (2*K)) Q := by
  obtain ⟨Q,hlocal,hmedium,hedges⟩ := D.toSpreadTripleDistribution.exists_sparse_repair
    hK (by omega) D.codegree D.many_edges hlarge
  refine ⟨Q,hlocal,?_,?_⟩
  · simpa only [Fintype.card_fin] using hmedium
  · simpa only [Fintype.card_fin] using (partial_spread_edge_margin hN).trans hedges

/-- The whole probabilistic part of Lemma 4.1 follows from the weaker
partial-system spread statement. This is a conditional implication, not
an assertion that the input existence theorem has already been proved. -/
theorem sparseBaseExistence_of_partialSpread
    (hspread : PartialSpreadExistence) : SparseBaseExistence := by
  obtain ⟨K,hK,N₀,hD⟩ := hspread
  obtain ⟨L,hL⟩ := exists_nat_gt (128*(K^2+localRecordConstant (2*K)))
  obtain ⟨hδ0,hδ1,_,_⟩ := mediumSparsityDelta_properties (show 0 < 2*K by positivity)
  refine ⟨mediumSparsityDelta (2*K),hδ0,hδ1,?_⟩
  apply eventually_atTop.mpr
  refine ⟨max N₀ (max 64 L),?_⟩
  intro n hn
  have hN₀ : N₀ ≤ n+1 := by omega
  obtain ⟨D⟩ := hD (n+1) hN₀
  apply D.exists_sparseBaseWitness hK (by omega)
  have hLn : (L : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast (show L ≤ n+1 by omega)
  exact hL.trans_le hLn

end SingleSpectrum
