/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.TwoRootGroupingData
public import SingleSpectrum.Certificate.C5.PermutationEdgeMapData
public import SingleSpectrum.Certificate.C5.FiniteChunking
public import SingleSpectrum.Certificate.C5.RawBits
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.Fin

/-! # Checked bijection and exact edge-index transport

No test in this file quantifies over graph bitvectors.  The two inverse checks
have 720 inputs each; the role transport has 720 times eight inputs.
-/

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

theorem twoRoot_permutationPackedRows_length : permutationPackedRows.length = 720 := by
  decide +kernel

def twoRootOriginalMap (p : Fin 720) : Fin 20 → Fin 20 :=
  packedPermutationEdgeMap (permutationPackedRows.get
    ⟨p.val, by rw [twoRoot_permutationPackedRows_length]; exact p.isLt⟩)

def twoRootRoleIndices : Fin 8 → Fin 20 := ![0, 1, 4, 10, 2, 3, 9, 15]

private theorem checked_twoRoot_left_0 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (0 : Fin 45) j))
      (twoRootSymmetry (blockFin (0 : Fin 45) j)) = blockFin (0 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_1 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (1 : Fin 45) j))
      (twoRootSymmetry (blockFin (1 : Fin 45) j)) = blockFin (1 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_2 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (2 : Fin 45) j))
      (twoRootSymmetry (blockFin (2 : Fin 45) j)) = blockFin (2 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_3 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (3 : Fin 45) j))
      (twoRootSymmetry (blockFin (3 : Fin 45) j)) = blockFin (3 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_4 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (4 : Fin 45) j))
      (twoRootSymmetry (blockFin (4 : Fin 45) j)) = blockFin (4 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_5 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (5 : Fin 45) j))
      (twoRootSymmetry (blockFin (5 : Fin 45) j)) = blockFin (5 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_6 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (6 : Fin 45) j))
      (twoRootSymmetry (blockFin (6 : Fin 45) j)) = blockFin (6 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_7 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (7 : Fin 45) j))
      (twoRootSymmetry (blockFin (7 : Fin 45) j)) = blockFin (7 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_8 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (8 : Fin 45) j))
      (twoRootSymmetry (blockFin (8 : Fin 45) j)) = blockFin (8 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_9 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (9 : Fin 45) j))
      (twoRootSymmetry (blockFin (9 : Fin 45) j)) = blockFin (9 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_10 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (10 : Fin 45) j))
      (twoRootSymmetry (blockFin (10 : Fin 45) j)) = blockFin (10 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_11 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (11 : Fin 45) j))
      (twoRootSymmetry (blockFin (11 : Fin 45) j)) = blockFin (11 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_12 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (12 : Fin 45) j))
      (twoRootSymmetry (blockFin (12 : Fin 45) j)) = blockFin (12 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_13 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (13 : Fin 45) j))
      (twoRootSymmetry (blockFin (13 : Fin 45) j)) = blockFin (13 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_14 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (14 : Fin 45) j))
      (twoRootSymmetry (blockFin (14 : Fin 45) j)) = blockFin (14 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_15 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (15 : Fin 45) j))
      (twoRootSymmetry (blockFin (15 : Fin 45) j)) = blockFin (15 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_16 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (16 : Fin 45) j))
      (twoRootSymmetry (blockFin (16 : Fin 45) j)) = blockFin (16 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_17 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (17 : Fin 45) j))
      (twoRootSymmetry (blockFin (17 : Fin 45) j)) = blockFin (17 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_18 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (18 : Fin 45) j))
      (twoRootSymmetry (blockFin (18 : Fin 45) j)) = blockFin (18 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_19 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (19 : Fin 45) j))
      (twoRootSymmetry (blockFin (19 : Fin 45) j)) = blockFin (19 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_20 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (20 : Fin 45) j))
      (twoRootSymmetry (blockFin (20 : Fin 45) j)) = blockFin (20 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_21 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (21 : Fin 45) j))
      (twoRootSymmetry (blockFin (21 : Fin 45) j)) = blockFin (21 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_22 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (22 : Fin 45) j))
      (twoRootSymmetry (blockFin (22 : Fin 45) j)) = blockFin (22 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_23 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (23 : Fin 45) j))
      (twoRootSymmetry (blockFin (23 : Fin 45) j)) = blockFin (23 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_24 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (24 : Fin 45) j))
      (twoRootSymmetry (blockFin (24 : Fin 45) j)) = blockFin (24 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_25 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (25 : Fin 45) j))
      (twoRootSymmetry (blockFin (25 : Fin 45) j)) = blockFin (25 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_26 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (26 : Fin 45) j))
      (twoRootSymmetry (blockFin (26 : Fin 45) j)) = blockFin (26 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_27 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (27 : Fin 45) j))
      (twoRootSymmetry (blockFin (27 : Fin 45) j)) = blockFin (27 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_28 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (28 : Fin 45) j))
      (twoRootSymmetry (blockFin (28 : Fin 45) j)) = blockFin (28 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_29 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (29 : Fin 45) j))
      (twoRootSymmetry (blockFin (29 : Fin 45) j)) = blockFin (29 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_30 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (30 : Fin 45) j))
      (twoRootSymmetry (blockFin (30 : Fin 45) j)) = blockFin (30 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_31 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (31 : Fin 45) j))
      (twoRootSymmetry (blockFin (31 : Fin 45) j)) = blockFin (31 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_32 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (32 : Fin 45) j))
      (twoRootSymmetry (blockFin (32 : Fin 45) j)) = blockFin (32 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_33 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (33 : Fin 45) j))
      (twoRootSymmetry (blockFin (33 : Fin 45) j)) = blockFin (33 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_34 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (34 : Fin 45) j))
      (twoRootSymmetry (blockFin (34 : Fin 45) j)) = blockFin (34 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_35 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (35 : Fin 45) j))
      (twoRootSymmetry (blockFin (35 : Fin 45) j)) = blockFin (35 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_36 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (36 : Fin 45) j))
      (twoRootSymmetry (blockFin (36 : Fin 45) j)) = blockFin (36 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_37 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (37 : Fin 45) j))
      (twoRootSymmetry (blockFin (37 : Fin 45) j)) = blockFin (37 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_38 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (38 : Fin 45) j))
      (twoRootSymmetry (blockFin (38 : Fin 45) j)) = blockFin (38 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_39 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (39 : Fin 45) j))
      (twoRootSymmetry (blockFin (39 : Fin 45) j)) = blockFin (39 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_40 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (40 : Fin 45) j))
      (twoRootSymmetry (blockFin (40 : Fin 45) j)) = blockFin (40 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_41 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (41 : Fin 45) j))
      (twoRootSymmetry (blockFin (41 : Fin 45) j)) = blockFin (41 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_42 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (42 : Fin 45) j))
      (twoRootSymmetry (blockFin (42 : Fin 45) j)) = blockFin (42 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_43 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (43 : Fin 45) j))
      (twoRootSymmetry (blockFin (43 : Fin 45) j)) = blockFin (43 : Fin 45) j := by
  decide +kernel

private theorem checked_twoRoot_left_44 : ∀ j : Fin 16,
    twoRootUnclass (twoRootClass (blockFin (44 : Fin 45) j))
      (twoRootSymmetry (blockFin (44 : Fin 45) j)) = blockFin (44 : Fin 45) j := by
  decide +kernel

theorem twoRoot_left_inverse : ∀ p : Fin 720,
    twoRootUnclass (twoRootClass p) (twoRootSymmetry p) = p := by
  apply forall_fin_of_blocks (p := 45) (q := 16) (by decide +kernel)
  intro a
  fin_cases a
  · exact checked_twoRoot_left_0
  · exact checked_twoRoot_left_1
  · exact checked_twoRoot_left_2
  · exact checked_twoRoot_left_3
  · exact checked_twoRoot_left_4
  · exact checked_twoRoot_left_5
  · exact checked_twoRoot_left_6
  · exact checked_twoRoot_left_7
  · exact checked_twoRoot_left_8
  · exact checked_twoRoot_left_9
  · exact checked_twoRoot_left_10
  · exact checked_twoRoot_left_11
  · exact checked_twoRoot_left_12
  · exact checked_twoRoot_left_13
  · exact checked_twoRoot_left_14
  · exact checked_twoRoot_left_15
  · exact checked_twoRoot_left_16
  · exact checked_twoRoot_left_17
  · exact checked_twoRoot_left_18
  · exact checked_twoRoot_left_19
  · exact checked_twoRoot_left_20
  · exact checked_twoRoot_left_21
  · exact checked_twoRoot_left_22
  · exact checked_twoRoot_left_23
  · exact checked_twoRoot_left_24
  · exact checked_twoRoot_left_25
  · exact checked_twoRoot_left_26
  · exact checked_twoRoot_left_27
  · exact checked_twoRoot_left_28
  · exact checked_twoRoot_left_29
  · exact checked_twoRoot_left_30
  · exact checked_twoRoot_left_31
  · exact checked_twoRoot_left_32
  · exact checked_twoRoot_left_33
  · exact checked_twoRoot_left_34
  · exact checked_twoRoot_left_35
  · exact checked_twoRoot_left_36
  · exact checked_twoRoot_left_37
  · exact checked_twoRoot_left_38
  · exact checked_twoRoot_left_39
  · exact checked_twoRoot_left_40
  · exact checked_twoRoot_left_41
  · exact checked_twoRoot_left_42
  · exact checked_twoRoot_left_43
  · exact checked_twoRoot_left_44

private theorem checked_twoRoot_right_0 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (0 : Fin 45) j) = (0 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (0 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_1 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (1 : Fin 45) j) = (1 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (1 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_2 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (2 : Fin 45) j) = (2 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (2 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_3 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (3 : Fin 45) j) = (3 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (3 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_4 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (4 : Fin 45) j) = (4 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (4 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_5 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (5 : Fin 45) j) = (5 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (5 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_6 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (6 : Fin 45) j) = (6 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (6 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_7 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (7 : Fin 45) j) = (7 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (7 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_8 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (8 : Fin 45) j) = (8 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (8 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_9 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (9 : Fin 45) j) = (9 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (9 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_10 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (10 : Fin 45) j) = (10 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (10 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_11 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (11 : Fin 45) j) = (11 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (11 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_12 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (12 : Fin 45) j) = (12 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (12 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_13 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (13 : Fin 45) j) = (13 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (13 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_14 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (14 : Fin 45) j) = (14 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (14 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_15 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (15 : Fin 45) j) = (15 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (15 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_16 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (16 : Fin 45) j) = (16 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (16 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_17 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (17 : Fin 45) j) = (17 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (17 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_18 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (18 : Fin 45) j) = (18 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (18 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_19 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (19 : Fin 45) j) = (19 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (19 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_20 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (20 : Fin 45) j) = (20 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (20 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_21 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (21 : Fin 45) j) = (21 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (21 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_22 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (22 : Fin 45) j) = (22 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (22 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_23 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (23 : Fin 45) j) = (23 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (23 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_24 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (24 : Fin 45) j) = (24 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (24 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_25 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (25 : Fin 45) j) = (25 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (25 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_26 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (26 : Fin 45) j) = (26 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (26 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_27 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (27 : Fin 45) j) = (27 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (27 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_28 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (28 : Fin 45) j) = (28 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (28 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_29 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (29 : Fin 45) j) = (29 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (29 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_30 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (30 : Fin 45) j) = (30 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (30 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_31 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (31 : Fin 45) j) = (31 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (31 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_32 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (32 : Fin 45) j) = (32 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (32 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_33 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (33 : Fin 45) j) = (33 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (33 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_34 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (34 : Fin 45) j) = (34 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (34 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_35 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (35 : Fin 45) j) = (35 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (35 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_36 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (36 : Fin 45) j) = (36 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (36 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_37 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (37 : Fin 45) j) = (37 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (37 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_38 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (38 : Fin 45) j) = (38 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (38 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_39 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (39 : Fin 45) j) = (39 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (39 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_40 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (40 : Fin 45) j) = (40 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (40 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_41 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (41 : Fin 45) j) = (41 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (41 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_42 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (42 : Fin 45) j) = (42 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (42 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_43 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (43 : Fin 45) j) = (43 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (43 : Fin 45) j) = j := by
  decide +kernel

private theorem checked_twoRoot_right_44 : ∀ j : Fin 16,
    twoRootClass (twoRootUnclass (44 : Fin 45) j) = (44 : Fin 45) ∧
      twoRootSymmetry (twoRootUnclass (44 : Fin 45) j) = j := by
  decide +kernel

theorem twoRoot_right_inverse : ∀ c : Fin 45, ∀ s : Fin 16,
    twoRootClass (twoRootUnclass c s) = c ∧ twoRootSymmetry (twoRootUnclass c s) = s := by
  intro c
  fin_cases c
  · exact checked_twoRoot_right_0
  · exact checked_twoRoot_right_1
  · exact checked_twoRoot_right_2
  · exact checked_twoRoot_right_3
  · exact checked_twoRoot_right_4
  · exact checked_twoRoot_right_5
  · exact checked_twoRoot_right_6
  · exact checked_twoRoot_right_7
  · exact checked_twoRoot_right_8
  · exact checked_twoRoot_right_9
  · exact checked_twoRoot_right_10
  · exact checked_twoRoot_right_11
  · exact checked_twoRoot_right_12
  · exact checked_twoRoot_right_13
  · exact checked_twoRoot_right_14
  · exact checked_twoRoot_right_15
  · exact checked_twoRoot_right_16
  · exact checked_twoRoot_right_17
  · exact checked_twoRoot_right_18
  · exact checked_twoRoot_right_19
  · exact checked_twoRoot_right_20
  · exact checked_twoRoot_right_21
  · exact checked_twoRoot_right_22
  · exact checked_twoRoot_right_23
  · exact checked_twoRoot_right_24
  · exact checked_twoRoot_right_25
  · exact checked_twoRoot_right_26
  · exact checked_twoRoot_right_27
  · exact checked_twoRoot_right_28
  · exact checked_twoRoot_right_29
  · exact checked_twoRoot_right_30
  · exact checked_twoRoot_right_31
  · exact checked_twoRoot_right_32
  · exact checked_twoRoot_right_33
  · exact checked_twoRoot_right_34
  · exact checked_twoRoot_right_35
  · exact checked_twoRoot_right_36
  · exact checked_twoRoot_right_37
  · exact checked_twoRoot_right_38
  · exact checked_twoRoot_right_39
  · exact checked_twoRoot_right_40
  · exact checked_twoRoot_right_41
  · exact checked_twoRoot_right_42
  · exact checked_twoRoot_right_43
  · exact checked_twoRoot_right_44

def twoRootGroupingEquiv : Fin 720 ≃ (Fin 45 × Fin 16) where
  toFun p := (twoRootClass p, twoRootSymmetry p)
  invFun x := twoRootUnclass x.1 x.2
  left_inv := twoRoot_left_inverse
  right_inv x := Prod.ext (twoRoot_right_inverse x.1 x.2).1
    (twoRoot_right_inverse x.1 x.2).2

private theorem checked_twoRoot_roles_0 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (0 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (0 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (0 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_1 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (1 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (1 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (1 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_2 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (2 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (2 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (2 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_3 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (3 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (3 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (3 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_4 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (4 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (4 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (4 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_5 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (5 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (5 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (5 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_6 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (6 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (6 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (6 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_7 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (7 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (7 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (7 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_8 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (8 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (8 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (8 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_9 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (9 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (9 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (9 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_10 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (10 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (10 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (10 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_11 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (11 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (11 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (11 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_12 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (12 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (12 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (12 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_13 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (13 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (13 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (13 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_14 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (14 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (14 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (14 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_15 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (15 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (15 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (15 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_16 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (16 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (16 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (16 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_17 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (17 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (17 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (17 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_18 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (18 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (18 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (18 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_19 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (19 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (19 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (19 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_20 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (20 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (20 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (20 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_21 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (21 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (21 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (21 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_22 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (22 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (22 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (22 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_23 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (23 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (23 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (23 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_24 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (24 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (24 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (24 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_25 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (25 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (25 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (25 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_26 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (26 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (26 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (26 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_27 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (27 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (27 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (27 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_28 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (28 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (28 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (28 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_29 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (29 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (29 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (29 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_30 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (30 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (30 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (30 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_31 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (31 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (31 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (31 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_32 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (32 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (32 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (32 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_33 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (33 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (33 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (33 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_34 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (34 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (34 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (34 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_35 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (35 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (35 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (35 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_36 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (36 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (36 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (36 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_37 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (37 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (37 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (37 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_38 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (38 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (38 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (38 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_39 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (39 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (39 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (39 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_40 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (40 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (40 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (40 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_41 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (41 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (41 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (41 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_42 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (42 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (42 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (42 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_43 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (43 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (43 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (43 : Fin 45) j)) k) := by
  decide +kernel

private theorem checked_twoRoot_roles_44 : ∀ j : Fin 16,
    ∀ k : Fin 8,
      twoRootOriginalMap (blockFin (44 : Fin 45) j) (twoRootRoleIndices k) =
        twoRootCanonicalIndex (twoRootClass (blockFin (44 : Fin 45) j))
          (twoRootRole (twoRootSymmetry (blockFin (44 : Fin 45) j)) k) := by
  decide +kernel

theorem twoRoot_role_transport : ∀ p : Fin 720, ∀ k : Fin 8,
    twoRootOriginalMap p (twoRootRoleIndices k) =
      twoRootCanonicalIndex (twoRootClass p) (twoRootRole (twoRootSymmetry p) k) := by
  apply forall_fin_of_blocks (p := 45) (q := 16) (by decide +kernel)
  intro a
  fin_cases a
  · exact checked_twoRoot_roles_0
  · exact checked_twoRoot_roles_1
  · exact checked_twoRoot_roles_2
  · exact checked_twoRoot_roles_3
  · exact checked_twoRoot_roles_4
  · exact checked_twoRoot_roles_5
  · exact checked_twoRoot_roles_6
  · exact checked_twoRoot_roles_7
  · exact checked_twoRoot_roles_8
  · exact checked_twoRoot_roles_9
  · exact checked_twoRoot_roles_10
  · exact checked_twoRoot_roles_11
  · exact checked_twoRoot_roles_12
  · exact checked_twoRoot_roles_13
  · exact checked_twoRoot_roles_14
  · exact checked_twoRoot_roles_15
  · exact checked_twoRoot_roles_16
  · exact checked_twoRoot_roles_17
  · exact checked_twoRoot_roles_18
  · exact checked_twoRoot_roles_19
  · exact checked_twoRoot_roles_20
  · exact checked_twoRoot_roles_21
  · exact checked_twoRoot_roles_22
  · exact checked_twoRoot_roles_23
  · exact checked_twoRoot_roles_24
  · exact checked_twoRoot_roles_25
  · exact checked_twoRoot_roles_26
  · exact checked_twoRoot_roles_27
  · exact checked_twoRoot_roles_28
  · exact checked_twoRoot_roles_29
  · exact checked_twoRoot_roles_30
  · exact checked_twoRoot_roles_31
  · exact checked_twoRoot_roles_32
  · exact checked_twoRoot_roles_33
  · exact checked_twoRoot_roles_34
  · exact checked_twoRoot_roles_35
  · exact checked_twoRoot_roles_36
  · exact checked_twoRoot_roles_37
  · exact checked_twoRoot_roles_38
  · exact checked_twoRoot_roles_39
  · exact checked_twoRoot_roles_40
  · exact checked_twoRoot_roles_41
  · exact checked_twoRoot_roles_42
  · exact checked_twoRoot_roles_43
  · exact checked_twoRoot_roles_44

end SingleSpectrum.C5Certificate
