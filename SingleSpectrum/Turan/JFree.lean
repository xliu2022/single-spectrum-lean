/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.JFree
public import SingleSpectrum.Turan.LagrangianLowerBound

/-!
# The ordinary Turán density bound for the three-edge four-vertex hypergraph

The weighted neighborhood argument proves the one-third bound directly.
The two-covered density--Lagrangian identity transfers it to the ordinary
injective-copy Turán density, without an external de Caen theorem.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem rootedJ_edges_nonempty : rootedJ.edges.Nonempty := by decide

/-- The ordinary (non-induced, injective-copy) Turán density of
`J={012,013,023}` is at most one third. -/
theorem rootedJ_turanDensity_le_third : rootedJ.turanDensity ≤ 1 / 3 := by
  rw [turanDensity_eq_homAvoidingLagrangianSup_of_twoCovered
    rootedJ_edges_nonempty rootedJ_twoCovered]
  apply csSup_le (homAvoidingLagrangianValues_nonempty rootedJ_edges_nonempty)
  rintro x ⟨n, T, hJT, rfl⟩
  exact lagrangian_le_third_of_no_rootedJ_hom hJT

end SingleSpectrum
