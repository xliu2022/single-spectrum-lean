/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.ReinforcedProduct
public import SingleSpectrum.Turan.ReinforcedSupremum
public import SingleSpectrum.Turan.ProductCriterion
public import SingleSpectrum.Analysis.TransferClosure

/-! # Higher-uniformity transfer on the actual single-hypergraph spectrum

All suspensions, legal colorings, product exclusions and supremum arguments
are internal proofs. The density--Lagrangian identities remain explicit
parameters to keep this assembly independent of their proof; they are
supplied by `densityLagrangianBridge` in `Turan.DensityBridge`. Continuity
then transfers every closure point below the crossing threshold, as in
Theorem 7.1.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem transferMap_density_mem_closedSpectrum {k : ℕ} (hk : 1 ≤ k)
    (hbridge : DensityLagrangianBridge (k + 3))
    {W : Type} [Fintype W] [DecidableEq W] (F : RGraph 3 W)
    (hF : F.edges.Nonempty) (hFbridge : F.turanDensity = homAvoidingLagrangianSup F)
    (ha : F.turanDensity < crossingDensity (k + 3)) :
    transferMap (k + 3) F.turanDensity ∈ closedSingleTuranSpectrum (k + 3) := by
  apply mem_closedSpectrum_of_product_criterion hbridge
    (ReinforcedAvoiding F k ((k + 3) * (k + 2)))
    (reinforcedAvoiding_homClosed F k _)
    (reinforcedAvoiding_highProductExclusion F k hk hF ha)
    (reinforcedAvoiding_values_nonempty F k _ hF)
  · simpa only [transferMap, show (k + 3) - 1 = k + 2 by omega,
      show (k + 3) - 3 = k by omega] using
      reinforcedAvoiding_lagrangian_supremum F k ((k + 3) * (k + 2)) hF hFbridge
  · omega
  · exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
      ((crossingDensity_gt_half _).le.trans
        (crossingDensity_le_transferMap _ F.turanDensity_nonneg))
  · exact transferMap_lt_one (by omega) F.turanDensity_nonneg (turanDensity_lt_one hF)

theorem transferMap_single_mem_closedSpectrum {r : ℕ} (hr : 4 ≤ r)
    (hbridge3 : DensityLagrangianBridge 3) (hbridger : DensityLagrangianBridge r)
    {a : ℝ} (ha : a ∈ singleTuranSpectrum 3) (hsmall : a < crossingDensity r) :
    transferMap r a ∈ closedSingleTuranSpectrum r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 3 := ⟨r - 3, by omega⟩
  obtain ⟨n, F, hF, rfl⟩ := ha
  exact transferMap_density_mem_closedSpectrum (by omega) hbridger F hF
    (hbridge3 F hF) hsmall

/-- Theorem 7.1, for every closure point below the explicit crossing density.
The density-identity parameters are supplied by `densityLagrangianBridge`
in `Turan.DensityBridge`. -/
theorem transferMap_closedSpectrum_mem {r : ℕ} (hr : 4 ≤ r)
    (hbridge3 : DensityLagrangianBridge 3) (hbridger : DensityLagrangianBridge r)
    {a : ℝ} (ha : a ∈ closedSingleTuranSpectrum 3) (hsmall : a < crossingDensity r) :
    transferMap r a ∈ closedSingleTuranSpectrum r :=
  transferMap_mem_closedSpectrum_of_single
    (fun _ hmem hlt => transferMap_single_mem_closedSpectrum hr hbridge3 hbridger hmem hlt)
    ha hsmall

theorem uniformityTransfer_of_density_lagrangian_bridges {r : ℕ} (hr : 4 ≤ r)
    (hbridge3 : DensityLagrangianBridge 3) (hbridger : DensityLagrangianBridge r) :
    UniformityTransferStatement r :=
  uniformityTransfer_of_transferMap_on_single
    (fun _ hmem hlt => transferMap_single_mem_closedSpectrum hr hbridge3 hbridger hmem hlt)

end SingleSpectrum
