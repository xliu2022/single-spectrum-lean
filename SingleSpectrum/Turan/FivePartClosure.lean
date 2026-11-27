/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.FivePartSupremum
public import SingleSpectrum.Turan.ProductCriterion
public import SingleSpectrum.Analysis.FivePartRange
public import SingleSpectrum.Analysis.PaperAnalysis

/-!
# The five-part closure theorem

All construction, coloring, support, supremum and finite-product arguments
are proved for the actual hypergraphs. The theorems retain explicit parameters
for the density--Lagrangian identity and the numerical bound `π(C₅) < 12/25`.
The identity is proved by `densityLagrangianBridge` in `Turan.DensityBridge`;
the C5 bound is supplied by `Certificate.C5.CertifiedDensity` in `Construction.Main`.
The finite-product criterion and continuity prove closure under the actual
five-part operation.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph Set

theorem fivePart_mem_closedSpectrum_of_bridge
    (hbridge : DensityLagrangianBridge 3)
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    {U : Fin 5 → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (F : ∀ j, RGraph 3 (U j)) (hF : ∀ j, (F j).edges.Nonempty) :
    fivePart (fun j => (F j).turanDensity) ∈ closedSingleTuranSpectrum 3 := by
  apply mem_closedSpectrum_of_product_criterion hbridge (FivePartAvoiding F)
    (fivePartAvoiding_homClosed F) (fivePartAvoiding_highProductExclusion F hC)
    (fivePartClass_values_nonempty F hF)
    (fivePartClass_lagrangian_supremum F hF (fun j => hbridge (F j) (hF j)))
    (by decide)
  · exact (F 0).turanDensity_nonneg.trans (le_fivePart (fun j => (F j).turanDensity) 0)
  · exact fivePart_lt_one (fun j => turanDensity_lt_one (hF j))

/-- Theorem 1.5 with explicit density-identity and C5-bound parameters.
The identity is supplied by `Turan.DensityBridge`; the finite C5 certificate
is supplied by `Certificate.C5.CertifiedDensity` in `Construction.Main`.
Continuity of the actual five-part variational
operation extends the result from single forbidden densities to their closure. -/
theorem closedSingleTuranSpectrum_closedUnderFivePart
    (hbridge : DensityLagrangianBridge 3)
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ)) :
    ClosedUnderFivePart (closedSingleTuranSpectrum 3) := by
  have hbase : Set.pi Set.univ (fun _ : Fin 5 => singleTuranSpectrum 3) ⊆
      fivePart ⁻¹' closedSingleTuranSpectrum 3 := by
    intro a ha
    have hex (j : Fin 5) : ∃ n : ℕ, ∃ F : RGraph 3 (Fin n),
        F.edges.Nonempty ∧ F.turanDensity = a j := ha j (Set.mem_univ j)
    choose n F hF hvalue using hex
    have h := fivePart_mem_closedSpectrum_of_bridge hbridge hC F hF
    have hfun : (fun j => (F j).turanDensity) = a := funext hvalue
    change fivePart a ∈ closedSingleTuranSpectrum 3
    simpa only [hfun] using h
  have hclosed : IsClosed (fivePart ⁻¹' closedSingleTuranSpectrum 3) :=
    (isClosed_closedSingleTuranSpectrum 3).preimage continuous_fivePart
  have hclosure := closure_minimal hbase hclosed
  intro a ha
  apply hclosure
  exact mem_closure_pi.mpr (fun j _ => ha j)

end SingleSpectrum
