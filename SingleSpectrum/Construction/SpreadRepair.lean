/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadUnion
public import SingleSpectrum.Construction.SpreadTripleRepair
public import SingleSpectrum.Construction.MediumSparsity
public import SingleSpectrum.Hypergraph.SteinerCounting

/-!
# A sparse base from a spread Steiner distribution

This is the finite probability argument in Lemma 4.1. The overlap and the
number of local records have expectation linear in `N`. The exceptional
medium-set event has weight at most one half. A direct first-moment argument
therefore produces an outcome with total deletion cost at most `N²/64`.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

namespace SpreadSTSDistribution

variable {K : ℝ} {N : ℕ} (D : SpreadSTSDistribution K N)

theorem unionSystem_edge_count (ω : Fin D.sampleSize × Fin D.sampleSize) :
    ((D.unionSystem ω).edges.card : ℝ) + D.overlap ω =
      (N : ℝ)*((N : ℝ)-1)/3 := by
  have h1 : ((D.system ω.1).edges.card : ℝ) = (N : ℝ)*((N : ℝ)-1)/6 := by
    simpa only [Fintype.card_fin] using (D.steiner ω.1).card_edges_real
  have h2 : ((D.system ω.2).edges.card : ℝ) = (N : ℝ)*((N : ℝ)-1)/6 := by
    simpa only [Fintype.card_fin] using (D.steiner ω.2).card_edges_real
  have hcard : ((D.unionSystem ω).edges.card : ℝ)+D.overlap ω=
      ((D.system ω.1).edges.card : ℝ)+((D.system ω.2).edges.card : ℝ) :=
    D.toSpreadTripleDistribution.unionSystem_edge_count ω
  rw [h1,h2] at hcard
  linarith

include D in
/-- The repaired graph on the admissible order `N`, with an explicit margin
in the edge count retained for adding at most three isolated vertices. -/
theorem exists_sparse_repair (hK : 0 < K) (hN : 0 < N)
    (hlarge : 128*(K^2+localRecordConstant (2*K)) < (N : ℝ)) :
    ∃ Q : RGraph 3 (Fin N),
      Q.LocallyAdmissible 96 ∧
      (∀ S : Finset (Fin N), 96 ≤ S.card →
        (S.card : ℝ) ≤ mediumSparsityDelta (2*K)*(N : ℝ) →
        ((Q.induce S).edges.card : ℝ) ≤ (S.card : ℝ)^2/48) ∧
      (N : ℝ)*((N : ℝ)-1)/3 - (N : ℝ)^2/64 ≤ (Q.edges.card : ℝ) := by
  have hbound (ω : Fin D.sampleSize) :
      (N : ℝ)*((N : ℝ)-1)/6 ≤ ((D.system ω).edges.card : ℝ) := by
    exact le_of_eq (by simpa only [Fintype.card_fin] using (D.steiner ω).card_edges_real.symm)
  obtain ⟨Q,hlocal,hmedium,hedges⟩ := D.toSpreadTripleDistribution.exists_sparse_repair
    hK hN (fun ω => (D.steiner ω).codegree_le_one) hbound hlarge
  refine ⟨Q,hlocal,hmedium,?_⟩
  nlinarith

end SpreadSTSDistribution
end SingleSpectrum
