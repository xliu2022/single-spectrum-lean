/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.BFree
public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # The ordinary Turán upper bound for the four-edge graph `B` -/

@[expose] public section

namespace SingleSpectrum

open RGraph

/-- The required Füredi--Pikhurko--Simonovits bound for the actual ordinary
Turán density. The graph is two-covered, so its density--Lagrangian bridge
is the already proved elementary special case. -/
theorem fourEdgeB_turanDensity_le : fourEdgeB.turanDensity ≤ 4 / 9 := by
  have hE : fourEdgeB.edges.Nonempty := by decide
  rw [turanDensity_eq_homAvoidingLagrangianSup_of_twoCovered hE fourEdgeB_twoCovered]
  apply csSup_le (homAvoidingLagrangianValues_nonempty hE)
  rintro a ⟨n, T, hT, rfl⟩
  exact lagrangian_le_four_ninths_of_no_fourEdgeB hT

end SingleSpectrum
