/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Permutations
public import SingleSpectrum.Certificate.C5.ReductionActionData
public import SingleSpectrum.Certificate.C5.FiniteChunking

/-! # Exact action specialization for the stored reduction witnesses

These are the lexicographic witness permutations, independently of the
Mathlib permutation enumeration used by the score.  The original semantic
reduction predicate is preserved; only this proved equality may rewrite it.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

private abbrev actionCase (p : Fin 720) : Prop :=
  ∀ j : Fin 20, indexSix ((triplesSix j).image (sixPermutation p)) =
    reductionEdgeIndex p j

private theorem action_chunk_0 : ∀ p : Fin 16,
    actionCase (blockFin (0 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_1 : ∀ p : Fin 16,
    actionCase (blockFin (1 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_2 : ∀ p : Fin 16,
    actionCase (blockFin (2 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_3 : ∀ p : Fin 16,
    actionCase (blockFin (3 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_4 : ∀ p : Fin 16,
    actionCase (blockFin (4 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_5 : ∀ p : Fin 16,
    actionCase (blockFin (5 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_6 : ∀ p : Fin 16,
    actionCase (blockFin (6 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_7 : ∀ p : Fin 16,
    actionCase (blockFin (7 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_8 : ∀ p : Fin 16,
    actionCase (blockFin (8 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_9 : ∀ p : Fin 16,
    actionCase (blockFin (9 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_10 : ∀ p : Fin 16,
    actionCase (blockFin (10 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_11 : ∀ p : Fin 16,
    actionCase (blockFin (11 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_12 : ∀ p : Fin 16,
    actionCase (blockFin (12 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_13 : ∀ p : Fin 16,
    actionCase (blockFin (13 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_14 : ∀ p : Fin 16,
    actionCase (blockFin (14 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_15 : ∀ p : Fin 16,
    actionCase (blockFin (15 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_16 : ∀ p : Fin 16,
    actionCase (blockFin (16 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_17 : ∀ p : Fin 16,
    actionCase (blockFin (17 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_18 : ∀ p : Fin 16,
    actionCase (blockFin (18 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_19 : ∀ p : Fin 16,
    actionCase (blockFin (19 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_20 : ∀ p : Fin 16,
    actionCase (blockFin (20 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_21 : ∀ p : Fin 16,
    actionCase (blockFin (21 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_22 : ∀ p : Fin 16,
    actionCase (blockFin (22 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_23 : ∀ p : Fin 16,
    actionCase (blockFin (23 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_24 : ∀ p : Fin 16,
    actionCase (blockFin (24 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_25 : ∀ p : Fin 16,
    actionCase (blockFin (25 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_26 : ∀ p : Fin 16,
    actionCase (blockFin (26 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_27 : ∀ p : Fin 16,
    actionCase (blockFin (27 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_28 : ∀ p : Fin 16,
    actionCase (blockFin (28 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_29 : ∀ p : Fin 16,
    actionCase (blockFin (29 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_30 : ∀ p : Fin 16,
    actionCase (blockFin (30 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_31 : ∀ p : Fin 16,
    actionCase (blockFin (31 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_32 : ∀ p : Fin 16,
    actionCase (blockFin (32 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_33 : ∀ p : Fin 16,
    actionCase (blockFin (33 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_34 : ∀ p : Fin 16,
    actionCase (blockFin (34 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_35 : ∀ p : Fin 16,
    actionCase (blockFin (35 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_36 : ∀ p : Fin 16,
    actionCase (blockFin (36 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_37 : ∀ p : Fin 16,
    actionCase (blockFin (37 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_38 : ∀ p : Fin 16,
    actionCase (blockFin (38 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_39 : ∀ p : Fin 16,
    actionCase (blockFin (39 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_40 : ∀ p : Fin 16,
    actionCase (blockFin (40 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_41 : ∀ p : Fin 16,
    actionCase (blockFin (41 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_42 : ∀ p : Fin 16,
    actionCase (blockFin (42 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_43 : ∀ p : Fin 16,
    actionCase (blockFin (43 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

private theorem action_chunk_44 : ∀ p : Fin 16,
    actionCase (blockFin (44 : Fin 45) p) := by
  unfold actionCase
  decide +kernel

theorem reduction_edge_index : ∀ p : Fin 720, ∀ j : Fin 20,
    indexSix ((triplesSix j).image (sixPermutation p)) = reductionEdgeIndex p j := by
  change ∀ p, actionCase p
  apply forall_fin_of_blocks (p := 45) (q := 16) (by decide +kernel)
  intro a
  fin_cases a
  · exact action_chunk_0
  · exact action_chunk_1
  · exact action_chunk_2
  · exact action_chunk_3
  · exact action_chunk_4
  · exact action_chunk_5
  · exact action_chunk_6
  · exact action_chunk_7
  · exact action_chunk_8
  · exact action_chunk_9
  · exact action_chunk_10
  · exact action_chunk_11
  · exact action_chunk_12
  · exact action_chunk_13
  · exact action_chunk_14
  · exact action_chunk_15
  · exact action_chunk_16
  · exact action_chunk_17
  · exact action_chunk_18
  · exact action_chunk_19
  · exact action_chunk_20
  · exact action_chunk_21
  · exact action_chunk_22
  · exact action_chunk_23
  · exact action_chunk_24
  · exact action_chunk_25
  · exact action_chunk_26
  · exact action_chunk_27
  · exact action_chunk_28
  · exact action_chunk_29
  · exact action_chunk_30
  · exact action_chunk_31
  · exact action_chunk_32
  · exact action_chunk_33
  · exact action_chunk_34
  · exact action_chunk_35
  · exact action_chunk_36
  · exact action_chunk_37
  · exact action_chunk_38
  · exact action_chunk_39
  · exact action_chunk_40
  · exact action_chunk_41
  · exact action_chunk_42
  · exact action_chunk_43
  · exact action_chunk_44

def reductionPullSix (b : BitVec 20) (p : Fin 720) : BitVec 20 :=
  bitsOfFn (fun j => b.getLsbD (reductionEdgeIndex p j))

theorem pullSix_eq_reductionPullSix (b : BitVec 20) (p : Fin 720) :
    pullSix b (sixPermutation p) = reductionPullSix b p := by
  unfold pullSix reductionPullSix
  apply congrArg bitsOfFn
  funext j
  rw [reduction_edge_index]

end SingleSpectrum.C5Certificate
