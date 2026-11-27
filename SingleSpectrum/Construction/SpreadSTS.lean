/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadTriple

/-!
# The precise external spread-distribution input

This file defines the finite-distribution statement supplied by the
Jain--Pham theorem. It is an explicit proposition, not an axiom or an
assertion that this deep external theorem has been formally proved. The
definition contains only actual Steiner systems and the spread bound;
none of the sparse-base conclusions of Lemma 4.1 are built into it.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

structure SpreadSTSDistribution (K : ℝ) (N : ℕ) where
  sampleSize : ℕ
  law : FiniteLaw (Fin sampleSize)
  system : Fin sampleSize → RGraph 3 (Fin N)
  steiner : ∀ ω, (system ω).IsSteinerTripleSystem
  spread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
    law.event (fun ω => E ⊆ (system ω).edges) ≤ (K / (N : ℝ)) ^ E.card

def SpreadSTSDistribution.toSpreadTripleDistribution {K : ℝ} {N : ℕ}
    (D : SpreadSTSDistribution K N) : SpreadTripleDistribution K N where
  sampleSize := D.sampleSize
  law := D.law
  system := D.system
  spread := D.spread

/-- The unproved external Jain--Pham input, in exact finite-probability form. -/
def SpreadSTSExistence : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N % 6 = 1 ∨ N % 6 = 3) → Nonempty (SpreadSTSDistribution K N)

end SingleSpectrum
