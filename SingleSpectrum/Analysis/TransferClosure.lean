/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.TransferRange
public import SingleSpectrum.Targets

/-! # Extending the actual transfer map from densities to their closure -/

@[expose] public section

namespace SingleSpectrum

open Set

/-- Continuity extends the transfer theorem on single forbidden densities
to every closure point strictly below the crossing threshold. -/
theorem transferMap_mem_closedSpectrum_of_single {r : ℕ}
    (hmem : ∀ a ∈ singleTuranSpectrum 3,
      a < crossingDensity r → transferMap r a ∈ closedSingleTuranSpectrum r)
    {a : ℝ} (ha : a ∈ closedSingleTuranSpectrum 3) (hsmall : a < crossingDensity r) :
    transferMap r a ∈ closedSingleTuranSpectrum r := by
  have hsub : singleTuranSpectrum 3 ∩ Iio (crossingDensity r) ⊆
      transferMap r ⁻¹' closedSingleTuranSpectrum r := by
    intro x hx
    exact hmem x hx.1 hx.2
  have hclosed : IsClosed (transferMap r ⁻¹' closedSingleTuranSpectrum r) :=
    (isClosed_closedSingleTuranSpectrum r).preimage (continuous_transferMap r)
  apply closure_minimal hsub hclosed
  exact isOpen_Iio.closure_inter ⟨ha, hsmall⟩

theorem uniformityTransfer_of_transferMap_on_single {r : ℕ}
    (hmem : ∀ a ∈ singleTuranSpectrum 3,
      a < crossingDensity r → transferMap r a ∈ closedSingleTuranSpectrum r) :
    UniformityTransferStatement r := by
  refine ⟨transferMap r, (continuous_transferMap r).continuousOn, ?_, ?_⟩
  · exact (strictMonoOn_transferMap r).mono (fun _ hx => hx.1)
  · intro a ha hI
    exact transferMap_mem_closedSpectrum_of_single hmem ha
      (hI.2.trans_lt (crossingDensity_gt_half r))

end SingleSpectrum
