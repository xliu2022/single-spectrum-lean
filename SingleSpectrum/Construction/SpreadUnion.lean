/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadSTS
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Two independent spread Steiner systems

The union has codegree at most two. Its spread bound is obtained by assigning
each prescribed triple to one of the two samples and summing over the
assignments. Independence is the exact product-law identity. The expected
overlap is bounded by the singleton spread probabilities.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

namespace SpreadSTSDistribution

variable {K : ℝ} {N : ℕ} (D : SpreadSTSDistribution K N)

abbrev unionLaw := D.law.prod D.law

def unionSystem (ω : Fin D.sampleSize × Fin D.sampleSize) : RGraph 3 (Fin N) :=
  (D.system ω.1).edgeUnion (D.system ω.2)

theorem unionSystem_codegree (ω : Fin D.sampleSize × Fin D.sampleSize) :
    (D.unionSystem ω).CodegreeLe 2 :=
  (D.steiner ω.1).codegree_edgeUnion_le_two (D.steiner ω.2)

/-- Equation (4.3), obtained from the generic spread-union calculation. -/
theorem union_spread (hK : 0 ≤ K) (E : Finset (Finset (Fin N)))
    (hE : ∀ e ∈ E, e.card = 3) :
    D.unionLaw.event (fun ω => E ⊆ (D.unionSystem ω).edges) ≤
      (2*K/(N : ℝ))^E.card :=
  D.toSpreadTripleDistribution.union_spread hK E hE

def overlap (ω : Fin D.sampleSize × Fin D.sampleSize) : ℝ :=
  (((D.system ω.1).edges ∩ (D.system ω.2).edges).card : ℝ)

theorem overlap_nonneg (ω : Fin D.sampleSize × Fin D.sampleSize) : 0 ≤ D.overlap ω :=
  Nat.cast_nonneg _

theorem expected_overlap_le (hK : 0 ≤ K) :
    D.unionLaw.expect D.overlap ≤ (N.choose 3 : ℝ)*(K/(N : ℝ))^2 :=
  D.toSpreadTripleDistribution.expected_overlap_le hK

theorem expected_overlap_le_linear (hK : 0 ≤ K) (hN : 0 < N) :
    D.unionLaw.expect D.overlap ≤ K^2*(N : ℝ) :=
  D.toSpreadTripleDistribution.expected_overlap_le_linear hK hN

end SpreadSTSDistribution
end SingleSpectrum
