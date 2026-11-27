/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.Spectrum
public import SingleSpectrum.Analysis.PaperAnalysis
public import Mathlib.Topology.Order.IntermediateValue

/-! # Exact targets and the proved analytic reduction

`PaperMainStatement` records Theorem 1.1 as a proposition. This module defines
the three-uniform interval and higher-uniformity transfer interfaces, proves
the analytic reduction from a cone sequence and five-part closure, and gives
the logical assembly across uniformities. The concrete constructions are
connected to these interfaces in `Construction.Main`.
-/

@[expose] public section

namespace SingleSpectrum
open Set Filter
open scoped Topology

/-- The closure of the single-forbidden-hypergraph spectrum contains a
nondegenerate closed interval. -/
def SpectrumClosureHasInterval (r : ℕ) : Prop :=
  ∃ a b : ℝ, a < b ∧ Icc a b ⊆ closedSingleTuranSpectrum r

/-- The exact main statement of Chen--Liu, Theorem 1.1.
This definition records the target; it does not assert its truth. -/
def PaperMainStatement : Prop :=
  ∀ r : ℕ, 3 ≤ r → SpectrumClosureHasInterval r

/-- The sharper three-uniform interval target from Section 6. -/
def ThreeUniformIntervalStatement : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    Icc intervalEndpoint (intervalEndpoint + ε) ⊆ closedSingleTuranSpectrum 3 ∧
    intervalEndpoint + ε < 1 / 2

theorem ThreeUniformIntervalStatement.hasInterval
    (h : ThreeUniformIntervalStatement) : SpectrumClosureHasInterval 3 := by
  obtain ⟨ε, hε, hI, _⟩ := h
  exact ⟨intervalEndpoint, intervalEndpoint + ε, by linarith, hI⟩

/-- The exact analytic implication needed after the cone sequence and
five-part closure theorem have been established. Both inputs are explicit. -/
theorem three_uniform_interval_of_cubic_sequence_and_fivePart
    {a : ℕ → ℝ} {C : ℝ}
    (hmem : ∀ᶠ n in atTop, a n ∈ closedSingleTuranSpectrum 3)
    (herror : ∀ᶠ n : ℕ in atTop,
      (1 / 9 : ℝ) / ((n : ℝ) + 1) ≤ a n - 4 / 9 ∧
      a n - 4 / 9 ≤ (1 / 9 : ℝ) / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3)
    (hfive : ClosedUnderFivePart (closedSingleTuranSpectrum 3)) :
    ThreeUniformIntervalStatement :=
  closed_set_interval_of_cubic_approximation (isClosed_closedSingleTuranSpectrum 3)
    hmem (by norm_num : (0 : ℝ) < 1 / 9) herror hfive

/-- The precise transfer property from Theorem 7.1. Its proof is assembled
in `Turan.UniformityTransfer`; this module records the interface. -/
def UniformityTransferStatement (r : ℕ) : Prop :=
  ∃ ψ : ℝ → ℝ,
    ContinuousOn ψ (Icc (0 : ℝ) (1 / 2)) ∧
    StrictMonoOn ψ (Icc (0 : ℝ) (1 / 2)) ∧
    ∀ a ∈ closedSingleTuranSpectrum 3,
      a ∈ Icc (0 : ℝ) (1 / 2) → ψ a ∈ closedSingleTuranSpectrum r

theorem spectrumClosureHasInterval_of_transfer {r : ℕ}
    (hthree : ThreeUniformIntervalStatement) (htransfer : UniformityTransferStatement r) :
    SpectrumClosureHasInterval r := by
  obtain ⟨ε, hε, hI, hhalf⟩ := hthree
  obtain ⟨ψ, hc, hm, hmap⟩ := htransfer
  have hab : intervalEndpoint < intervalEndpoint + ε := by linarith
  have hsub : Icc intervalEndpoint (intervalEndpoint + ε) ⊆ Icc (0 : ℝ) (1 / 2) := by
    intro x hx
    exact ⟨intervalEndpoint_pos.le.trans hx.1, hx.2.trans hhalf.le⟩
  refine ⟨ψ intervalEndpoint, ψ (intervalEndpoint + ε),
    hm (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hab.le (hc.mono hsub) hy
  exact hmap x (hI hx) (hsub hx)

/-- The final logical assembly of the main theorem, with both its three-uniform
input and the higher-uniformity transfer supplied explicitly. -/
theorem paper_main_of_three_uniform_and_transfers
    (hthree : ThreeUniformIntervalStatement)
    (htransfer : ∀ r : ℕ, 4 ≤ r → UniformityTransferStatement r) :
    PaperMainStatement := by
  intro r hr
  by_cases h : r = 3
  · subst r
    exact hthree.hasInterval
  · exact spectrumClosureHasInterval_of_transfer hthree (htransfer r (by omega))

end SingleSpectrum
