/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.ThreeUniform
public import SingleSpectrum.Construction.PartialSpreadExistence
public import SingleSpectrum.Turan.UniformityTransfer
public import SingleSpectrum.Turan.DensityBridge
public import SingleSpectrum.Turan.BFree
public import SingleSpectrum.Certificate.C5.CertifiedDensity

/-! # Unconditional assembly of the paper's main theorem

The general density formula, both auxiliary density bounds, and sparse-base
existence are proved internally. The final theorem supplies every input from
the analytic, hypergraph, finite-probability, finite-product, and exact finite
certificate constructions in this project. The intermediate assembly lemmas
retain explicit inputs for reuse.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem paper_main_of_density_bounds_and_sparse_bases
    (hbridge : ∀ r : ℕ, 3 ≤ r → DensityLagrangianBridge r)
    (hB : fourEdgeB.turanDensity ≤ (4 / 9 : ℝ))
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    (hbase : SparseBaseExistence) : PaperMainStatement := by
  have hthree := three_uniform_interval_of_paper_inputs (hbridge 3 (by omega)) hB hC hbase
  exact paper_main_of_three_uniform_and_transfers hthree (fun r hr =>
    uniformityTransfer_of_density_lagrangian_bridges hr (hbridge 3 (by omega)) (hbridge r (by omega)))

/-- The general density formula is discharged by its finite-sampling proof. -/
theorem paper_main_of_bounds_and_sparse_bases
    (hB : fourEdgeB.turanDensity ≤ (4 / 9 : ℝ))
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    (hbase : SparseBaseExistence) : PaperMainStatement :=
  paper_main_of_density_bounds_and_sparse_bases
    (fun r _ => densityLagrangianBridge r) hB hC hbase

/-- Both the general density identity and the B bound are supplied by
the project's internal proofs. -/
theorem paper_main_of_cycle_bound_and_sparse_bases
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    (hbase : SparseBaseExistence) : PaperMainStatement :=
  paper_main_of_bounds_and_sparse_bases fourEdgeB_turanDensity_le hC hbase

/-- Sparse-base existence is supplied by the finite triangle-removal and
repair construction, leaving only the C5 density bound as an input. -/
theorem paper_main_of_cycle_bound
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ)) : PaperMainStatement :=
  paper_main_of_cycle_bound_and_sparse_bases hC sparseBaseExistence

/-- Chen--Liu, Theorem 1.1: for every uniformity at least three, the closure
of the single-forbidden-hypergraph Turán spectrum contains a nondegenerate
closed interval. All auxiliary inputs are supplied by internal proofs. -/
theorem paper_main : PaperMainStatement :=
  paper_main_of_cycle_bound tightFiveCycle_turanDensity_lt_twelve_twentyFive

end SingleSpectrum
