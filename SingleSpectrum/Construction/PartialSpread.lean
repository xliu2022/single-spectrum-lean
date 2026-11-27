/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadTriple

/-!
# The weaker partial-system spread statement

Full pair coverage is unnecessary for the sparse-base construction. The
input here asks only for codegree at most one, at least `33 N²/200 - 1`
triples in every sample, and a `K/N` spread bound. It has no congruence
restriction on `N`. This file defines the proposition; it does not assert
the existence of such distributions or assume quasirandom preservation.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

structure PartialSpreadDistribution (K : ℝ) (N : ℕ)
    extends SpreadTripleDistribution K N where
  codegree : ∀ ω, (system ω).CodegreeLe 1
  many_edges : ∀ ω, 33*(N : ℝ)^2/200 - 1 ≤ ((system ω).edges.card : ℝ)

/-- An eventual existence statement for dense spread partial triple
systems. There is deliberately no Steiner congruence condition. -/
def PartialSpreadExistence : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    Nonempty (PartialSpreadDistribution K N)

end SingleSpectrum
