/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadTriple
public import SingleSpectrum.Construction.MediumSparsity

/-!
# Repairing two independent spread partial triple systems

Only codegree one and a lower edge-count bound for each sample are used.
The construction is the actual union followed by the recorded deletions.
The first-moment and geometric union bounds select a suitable outcome.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

namespace SpreadTripleDistribution

variable {K : ℝ} {N : ℕ} (D : SpreadTripleDistribution K N)

/-- The repair loses at most `N²/64` edges beyond the double lower bound
for one sample; overlap is charged to the same deletion budget. -/
theorem exists_sparse_repair (hK : 0 < K) (hN : 0 < N)
    (hcodegree : ∀ ω, (D.system ω).CodegreeLe 1)
    {b : ℝ} (hedges : ∀ ω, b ≤ ((D.system ω).edges.card : ℝ))
    (hlarge : 128*(K^2+localRecordConstant (2*K)) < (N : ℝ)) :
    ∃ Q : RGraph 3 (Fin N),
      Q.LocallyAdmissible 96 ∧
      (∀ S : Finset (Fin N), 96 ≤ S.card →
        (S.card : ℝ) ≤ mediumSparsityDelta (2*K)*(N : ℝ) →
        ((Q.induce S).edges.card : ℝ) ≤ (S.card : ℝ)^2/48) ∧
      2*b - (N : ℝ)^2/64 ≤ (Q.edges.card : ℝ) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let cost : (Fin D.sampleSize × Fin D.sampleSize) → ℝ := fun ω =>
    D.overlap ω + ((localRecords (D.unionSystem ω)).card : ℝ)
  have hcost0 (ω : Fin D.sampleSize × Fin D.sampleSize) : 0 ≤ cost ω :=
    add_nonneg (D.overlap_nonneg ω) (Nat.cast_nonneg _)
  have hrecords := expect_localRecords_le D.unionLaw D.unionSystem
    (by positivity : 0 ≤ 2*K) hN (D.union_spread hK.le)
  have hoverlap := D.expected_overlap_le_linear hK.le hN
  have hcost : D.unionLaw.expect cost ≤ (K^2+localRecordConstant (2*K))*(N : ℝ) := by
    dsimp only [cost]
    rw [FiniteLaw.expect_add]
    nlinarith
  have hcostSmall : D.unionLaw.expect cost < ((N : ℝ)^2/64)/2 := by
    have h := mul_lt_mul_of_pos_right hlarge hN'
    nlinarith
  have hmedium := mediumSparsityFailure_probability_le_half D.unionLaw D.unionSystem
    (by positivity : 0 < 2*K) hN (D.union_spread hK.le)
  obtain ⟨ω,hgood,hbudget⟩ := D.unionLaw.exists_good_of_expect_lt
    (fun ω => MediumSparsityFailure (mediumSparsityDelta (2*K)) (D.unionSystem ω))
    cost hcost0 (by positivity : 0 < (N : ℝ)^2/64) hmedium hcostSmall
  refine ⟨localRepair (D.unionSystem ω),
    localRepair_locallyAdmissible _ (D.unionSystem_codegree hcodegree ω),?_,?_⟩
  · intro S hS hSδ
    have hmed : (((D.unionSystem ω).induce S).edges.card : ℝ) ≤ (S.card : ℝ)^2/48 := by
      apply le_of_not_gt
      intro hviol
      exact hgood ⟨S,hS,hSδ,hviol⟩
    have hsub : (((localRepair (D.unionSystem ω)).induce S).edges.card : ℝ) ≤
        (((D.unionSystem ω).induce S).edges.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (fun e => e ⊆ S) (localRepair_subset (D.unionSystem ω)))
    exact hsub.trans hmed
  · have hcard := D.unionSystem_edge_count ω
    have h₁ := hedges ω.1
    have h₂ := hedges ω.2
    have hrepair := localRepair_edge_count (D.unionSystem ω)
    change D.overlap ω + ((localRecords (D.unionSystem ω)).card : ℝ) ≤ (N : ℝ)^2/64 at hbudget
    nlinarith

end SpreadTripleDistribution
end SingleSpectrum
