/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SparseSequence
public import SingleSpectrum.Targets
public import SingleSpectrum.Turan.ConeClass
public import SingleSpectrum.Turan.FivePartClosure

/-! # Assembling the three-uniform construction and analysis

The first theorem combines the sparse-base sequence with explicit cone
membership and five-part closure interfaces. The second supplies those two
interfaces from the actual class constructions, retaining parameters for the
density identity, the B and C5 bounds, and sparse-base existence. The identity,
B bound, and sparse-base assertion are proved in `Turan.DensityBridge`,
`Turan.BFree`, and `Construction.PartialSpreadExistence`, respectively, and
are supplied in `Construction.Main`, together with the finite C5 certificate
from `Certificate.C5.CertifiedDensity`.
-/

@[expose] public section

namespace SingleSpectrum
open Set Filter RGraph
open scoped Topology

theorem three_uniform_interval_of_sparse_bases_and_closure
    (hbase : SparseBaseExistence)
    (hcone : ∀ {V : Type} [Fintype V] [DecidableEq V] (Q : RGraph 3 V),
      Q.LocallyAdmissible 12 →
        max (4 / 9) Q.cone.lagrangian ∈ closedSingleTuranSpectrum 3)
    (hfive : ClosedUnderFivePart (closedSingleTuranSpectrum 3)) :
    ThreeUniformIntervalStatement := by
  obtain ⟨δ, _, R, hR⟩ := exists_cubic_cone_sequence hbase
  let a : ℕ → ℝ := fun n => (R n).cone.lagrangian
  have hmem : ∀ᶠ n in atTop, a n ∈ closedSingleTuranSpectrum 3 := by
    filter_upwards [hR] with n hn
    have hlo : (4 : ℝ) / 9 ≤ (R n).cone.lagrangian := by
      have hnonneg : (0 : ℝ) ≤ (1 / 9) / ((n : ℝ) + 1) := by positivity
      linarith [hn.2.1]
    simpa only [max_eq_right hlo] using hcone (R n) hn.1
  apply three_uniform_interval_of_cubic_sequence_and_fivePart
    (a := a) (C := 48000 / δ ^ 3) hmem _ hfive
  exact hR.mono (fun _ hn => hn.2)

/-- The three-uniform interval theorem with explicit density-identity,
B-bound, C5-bound, and sparse-base parameters. `Construction.Main` supplies
the identity, both density bounds, and sparse bases from their internal proofs.
All intervening constructions are proved. -/
theorem three_uniform_interval_of_paper_inputs
    (hbridge : DensityLagrangianBridge 3)
    (hB : fourEdgeB.turanDensity ≤ (4 / 9 : ℝ))
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    (hbase : SparseBaseExistence) : ThreeUniformIntervalStatement := by
  exact three_uniform_interval_of_sparse_bases_and_closure hbase
    (fun Q hQ => cone_value_mem_closedSingleTuranSpectrum Q hbridge hB hQ)
    (closedSingleTuranSpectrum_closedUnderFivePart hbridge hC)

end SingleSpectrum
