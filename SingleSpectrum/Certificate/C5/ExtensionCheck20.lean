/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.FiniteChecks
public import SingleSpectrum.Certificate.C5.ReductionAction
public import SingleSpectrum.Certificate.C5.FiniteChunking

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

private abbrev finiteCase (j : Fin 1024) : Prop :=
  ReductionValid (joinSix (rootRepresentative 20) (BitVec.ofFin j))
    (reductionRecord 20 j)

private theorem checked_chunk_0 : ∀ j : Fin 32,
    finiteCase (blockFin (0 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_1 : ∀ j : Fin 32,
    finiteCase (blockFin (1 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_2 : ∀ j : Fin 32,
    finiteCase (blockFin (2 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_3 : ∀ j : Fin 32,
    finiteCase (blockFin (3 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_4 : ∀ j : Fin 32,
    finiteCase (blockFin (4 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_5 : ∀ j : Fin 32,
    finiteCase (blockFin (5 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_6 : ∀ j : Fin 32,
    finiteCase (blockFin (6 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_7 : ∀ j : Fin 32,
    finiteCase (blockFin (7 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_8 : ∀ j : Fin 32,
    finiteCase (blockFin (8 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_9 : ∀ j : Fin 32,
    finiteCase (blockFin (9 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_10 : ∀ j : Fin 32,
    finiteCase (blockFin (10 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_11 : ∀ j : Fin 32,
    finiteCase (blockFin (11 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_12 : ∀ j : Fin 32,
    finiteCase (blockFin (12 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_13 : ∀ j : Fin 32,
    finiteCase (blockFin (13 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_14 : ∀ j : Fin 32,
    finiteCase (blockFin (14 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_15 : ∀ j : Fin 32,
    finiteCase (blockFin (15 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_16 : ∀ j : Fin 32,
    finiteCase (blockFin (16 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_17 : ∀ j : Fin 32,
    finiteCase (blockFin (17 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_18 : ∀ j : Fin 32,
    finiteCase (blockFin (18 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_19 : ∀ j : Fin 32,
    finiteCase (blockFin (19 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_20 : ∀ j : Fin 32,
    finiteCase (blockFin (20 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_21 : ∀ j : Fin 32,
    finiteCase (blockFin (21 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_22 : ∀ j : Fin 32,
    finiteCase (blockFin (22 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_23 : ∀ j : Fin 32,
    finiteCase (blockFin (23 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_24 : ∀ j : Fin 32,
    finiteCase (blockFin (24 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_25 : ∀ j : Fin 32,
    finiteCase (blockFin (25 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_26 : ∀ j : Fin 32,
    finiteCase (blockFin (26 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_27 : ∀ j : Fin 32,
    finiteCase (blockFin (27 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_28 : ∀ j : Fin 32,
    finiteCase (blockFin (28 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_29 : ∀ j : Fin 32,
    finiteCase (blockFin (29 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_30 : ∀ j : Fin 32,
    finiteCase (blockFin (30 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

private theorem checked_chunk_31 : ∀ j : Fin 32,
    finiteCase (blockFin (31 : Fin 32) j) := by
  simp only [finiteCase, ReductionValid, pullSix_eq_reductionPullSix]
  decide +kernel

theorem extensionReduction_20 : ∀ j : Fin 1024,
    ReductionValid (joinSix (rootRepresentative 20) (BitVec.ofFin j))
      (reductionRecord 20 j) := by
  change ∀ i, finiteCase i
  apply forall_fin_of_blocks (p := 32) (q := 32) (by decide +kernel)
  intro a
  fin_cases a
  · exact checked_chunk_0
  · exact checked_chunk_1
  · exact checked_chunk_2
  · exact checked_chunk_3
  · exact checked_chunk_4
  · exact checked_chunk_5
  · exact checked_chunk_6
  · exact checked_chunk_7
  · exact checked_chunk_8
  · exact checked_chunk_9
  · exact checked_chunk_10
  · exact checked_chunk_11
  · exact checked_chunk_12
  · exact checked_chunk_13
  · exact checked_chunk_14
  · exact checked_chunk_15
  · exact checked_chunk_16
  · exact checked_chunk_17
  · exact checked_chunk_18
  · exact checked_chunk_19
  · exact checked_chunk_20
  · exact checked_chunk_21
  · exact checked_chunk_22
  · exact checked_chunk_23
  · exact checked_chunk_24
  · exact checked_chunk_25
  · exact checked_chunk_26
  · exact checked_chunk_27
  · exact checked_chunk_28
  · exact checked_chunk_29
  · exact checked_chunk_30
  · exact checked_chunk_31

end SingleSpectrum.C5Certificate
