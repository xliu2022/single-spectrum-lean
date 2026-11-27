/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.ReductionAction
public import SingleSpectrum.Certificate.C5.PermutationEdgeMapData
public import SingleSpectrum.Certificate.C5.PermutationEnumToLexData
public import SingleSpectrum.Certificate.C5.FiniteChunking
public import Mathlib.Data.Fintype.Perm

/-! # The score's permutation table via the proved witness action

The finite checks compare 720 times six vertex images and 720 packed natural
number rows. The existing `reduction_edge_index` supplies the action on triples;
no new finite check computes a `Finset.image`. The public list identity has
the same statement as the direct action-check implementation.
-/

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

private theorem permutationList_length :
    (permsOfList (List.finRange 6)).length = 720 := by
  rw [length_permsOfList, List.length_finRange]
  decide +kernel

private theorem permutationPackedRows_length : permutationPackedRows.length = 720 := by
  decide +kernel

private theorem permutationEdgeMaps_length : permutationEdgeMaps.length = 720 := by
  simpa only [permutationEdgeMaps, List.length_map] using permutationPackedRows_length

private def enumeratedPermutation (p : Fin 720) : Equiv.Perm (Fin 6) :=
  (permsOfList (List.finRange 6)).get
    ⟨p.val, by rw [permutationList_length]; exact p.isLt⟩

private def permutationPackedRowAt (p : Fin 720) : Nat :=
  permutationPackedRows.get
    ⟨p.val, by rw [permutationPackedRows_length]; exact p.isLt⟩

private def permutationEdgeMapAt (p : Fin 720) : Fin 20 → Fin 20 :=
  packedPermutationEdgeMap (permutationPackedRowAt p)

private abbrev vertexCorrect (p : Fin 720) : Prop :=
  ∀ v : Fin 6,
    enumeratedPermutation p v = sixPermutationFun (enumToLex p) v

private abbrev packedRowCorrect (p : Fin 720) : Prop :=
  permutationPackedRowAt p = reductionActionRows.get (enumToLex p).val

private theorem checked_vertex_0 : ∀ j : Fin 16,
    vertexCorrect (blockFin (0 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_1 : ∀ j : Fin 16,
    vertexCorrect (blockFin (1 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_2 : ∀ j : Fin 16,
    vertexCorrect (blockFin (2 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_3 : ∀ j : Fin 16,
    vertexCorrect (blockFin (3 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_4 : ∀ j : Fin 16,
    vertexCorrect (blockFin (4 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_5 : ∀ j : Fin 16,
    vertexCorrect (blockFin (5 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_6 : ∀ j : Fin 16,
    vertexCorrect (blockFin (6 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_7 : ∀ j : Fin 16,
    vertexCorrect (blockFin (7 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_8 : ∀ j : Fin 16,
    vertexCorrect (blockFin (8 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_9 : ∀ j : Fin 16,
    vertexCorrect (blockFin (9 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_10 : ∀ j : Fin 16,
    vertexCorrect (blockFin (10 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_11 : ∀ j : Fin 16,
    vertexCorrect (blockFin (11 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_12 : ∀ j : Fin 16,
    vertexCorrect (blockFin (12 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_13 : ∀ j : Fin 16,
    vertexCorrect (blockFin (13 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_14 : ∀ j : Fin 16,
    vertexCorrect (blockFin (14 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_15 : ∀ j : Fin 16,
    vertexCorrect (blockFin (15 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_16 : ∀ j : Fin 16,
    vertexCorrect (blockFin (16 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_17 : ∀ j : Fin 16,
    vertexCorrect (blockFin (17 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_18 : ∀ j : Fin 16,
    vertexCorrect (blockFin (18 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_19 : ∀ j : Fin 16,
    vertexCorrect (blockFin (19 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_20 : ∀ j : Fin 16,
    vertexCorrect (blockFin (20 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_21 : ∀ j : Fin 16,
    vertexCorrect (blockFin (21 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_22 : ∀ j : Fin 16,
    vertexCorrect (blockFin (22 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_23 : ∀ j : Fin 16,
    vertexCorrect (blockFin (23 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_24 : ∀ j : Fin 16,
    vertexCorrect (blockFin (24 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_25 : ∀ j : Fin 16,
    vertexCorrect (blockFin (25 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_26 : ∀ j : Fin 16,
    vertexCorrect (blockFin (26 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_27 : ∀ j : Fin 16,
    vertexCorrect (blockFin (27 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_28 : ∀ j : Fin 16,
    vertexCorrect (blockFin (28 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_29 : ∀ j : Fin 16,
    vertexCorrect (blockFin (29 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_30 : ∀ j : Fin 16,
    vertexCorrect (blockFin (30 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_31 : ∀ j : Fin 16,
    vertexCorrect (blockFin (31 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_32 : ∀ j : Fin 16,
    vertexCorrect (blockFin (32 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_33 : ∀ j : Fin 16,
    vertexCorrect (blockFin (33 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_34 : ∀ j : Fin 16,
    vertexCorrect (blockFin (34 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_35 : ∀ j : Fin 16,
    vertexCorrect (blockFin (35 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_36 : ∀ j : Fin 16,
    vertexCorrect (blockFin (36 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_37 : ∀ j : Fin 16,
    vertexCorrect (blockFin (37 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_38 : ∀ j : Fin 16,
    vertexCorrect (blockFin (38 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_39 : ∀ j : Fin 16,
    vertexCorrect (blockFin (39 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_40 : ∀ j : Fin 16,
    vertexCorrect (blockFin (40 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_41 : ∀ j : Fin 16,
    vertexCorrect (blockFin (41 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_42 : ∀ j : Fin 16,
    vertexCorrect (blockFin (42 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_43 : ∀ j : Fin 16,
    vertexCorrect (blockFin (43 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem checked_vertex_44 : ∀ j : Fin 16,
    vertexCorrect (blockFin (44 : Fin 45) j) := by
  unfold vertexCorrect
  decide +kernel

private theorem vertex_correct : ∀ p : Fin 720, vertexCorrect p := by
  apply forall_fin_of_blocks (p := 45) (q := 16) (by decide +kernel)
  intro a
  fin_cases a
  · exact checked_vertex_0
  · exact checked_vertex_1
  · exact checked_vertex_2
  · exact checked_vertex_3
  · exact checked_vertex_4
  · exact checked_vertex_5
  · exact checked_vertex_6
  · exact checked_vertex_7
  · exact checked_vertex_8
  · exact checked_vertex_9
  · exact checked_vertex_10
  · exact checked_vertex_11
  · exact checked_vertex_12
  · exact checked_vertex_13
  · exact checked_vertex_14
  · exact checked_vertex_15
  · exact checked_vertex_16
  · exact checked_vertex_17
  · exact checked_vertex_18
  · exact checked_vertex_19
  · exact checked_vertex_20
  · exact checked_vertex_21
  · exact checked_vertex_22
  · exact checked_vertex_23
  · exact checked_vertex_24
  · exact checked_vertex_25
  · exact checked_vertex_26
  · exact checked_vertex_27
  · exact checked_vertex_28
  · exact checked_vertex_29
  · exact checked_vertex_30
  · exact checked_vertex_31
  · exact checked_vertex_32
  · exact checked_vertex_33
  · exact checked_vertex_34
  · exact checked_vertex_35
  · exact checked_vertex_36
  · exact checked_vertex_37
  · exact checked_vertex_38
  · exact checked_vertex_39
  · exact checked_vertex_40
  · exact checked_vertex_41
  · exact checked_vertex_42
  · exact checked_vertex_43
  · exact checked_vertex_44

private theorem checked_packed_row_0 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (0 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_1 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (1 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_2 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (2 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_3 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (3 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_4 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (4 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_5 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (5 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_6 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (6 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_7 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (7 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_8 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (8 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_9 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (9 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_10 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (10 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_11 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (11 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_12 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (12 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_13 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (13 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_14 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (14 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_15 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (15 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_16 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (16 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_17 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (17 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_18 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (18 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_19 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (19 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_20 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (20 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_21 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (21 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_22 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (22 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_23 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (23 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_24 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (24 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_25 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (25 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_26 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (26 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_27 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (27 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_28 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (28 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_29 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (29 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_30 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (30 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_31 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (31 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_32 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (32 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_33 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (33 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_34 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (34 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_35 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (35 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_36 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (36 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_37 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (37 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_38 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (38 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_39 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (39 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_40 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (40 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_41 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (41 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_42 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (42 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_43 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (43 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem checked_packed_row_44 : ∀ j : Fin 16,
    packedRowCorrect (blockFin (44 : Fin 45) j) := by
  unfold packedRowCorrect
  decide +kernel

private theorem packed_row_correct : ∀ p : Fin 720, packedRowCorrect p := by
  apply forall_fin_of_blocks (p := 45) (q := 16) (by decide +kernel)
  intro a
  fin_cases a
  · exact checked_packed_row_0
  · exact checked_packed_row_1
  · exact checked_packed_row_2
  · exact checked_packed_row_3
  · exact checked_packed_row_4
  · exact checked_packed_row_5
  · exact checked_packed_row_6
  · exact checked_packed_row_7
  · exact checked_packed_row_8
  · exact checked_packed_row_9
  · exact checked_packed_row_10
  · exact checked_packed_row_11
  · exact checked_packed_row_12
  · exact checked_packed_row_13
  · exact checked_packed_row_14
  · exact checked_packed_row_15
  · exact checked_packed_row_16
  · exact checked_packed_row_17
  · exact checked_packed_row_18
  · exact checked_packed_row_19
  · exact checked_packed_row_20
  · exact checked_packed_row_21
  · exact checked_packed_row_22
  · exact checked_packed_row_23
  · exact checked_packed_row_24
  · exact checked_packed_row_25
  · exact checked_packed_row_26
  · exact checked_packed_row_27
  · exact checked_packed_row_28
  · exact checked_packed_row_29
  · exact checked_packed_row_30
  · exact checked_packed_row_31
  · exact checked_packed_row_32
  · exact checked_packed_row_33
  · exact checked_packed_row_34
  · exact checked_packed_row_35
  · exact checked_packed_row_36
  · exact checked_packed_row_37
  · exact checked_packed_row_38
  · exact checked_packed_row_39
  · exact checked_packed_row_40
  · exact checked_packed_row_41
  · exact checked_packed_row_42
  · exact checked_packed_row_43
  · exact checked_packed_row_44

private theorem enumeratedPermutation_eq_sixPermutation (p : Fin 720) :
    enumeratedPermutation p = sixPermutation (enumToLex p) := by
  apply Equiv.ext
  intro v
  exact vertex_correct p v

private theorem permutationEdgeMapAt_eq_reductionEdgeIndex (p : Fin 720) (i : Fin 20) :
    permutationEdgeMapAt p i = reductionEdgeIndex (enumToLex p) i := by
  change packedPermutationEdgeMap (permutationPackedRowAt p) i = _
  have hrow : permutationPackedRowAt p =
      reductionActionRows.get (enumToLex p).val := packed_row_correct p
  rw [hrow]
  rfl

private theorem permutationEdgeMapAt_correct (p : Fin 720) (i : Fin 20) :
    indexSix ((triplesSix i).image (enumeratedPermutation p)) =
      permutationEdgeMapAt p i := by
  rw [enumeratedPermutation_eq_sixPermutation, reduction_edge_index]
  exact (permutationEdgeMapAt_eq_reductionEdgeIndex p i).symm

theorem permutationEdgeMaps_correct :
    (permsOfList (List.finRange 6)).map
      (fun (σ : Equiv.Perm (Fin 6)) (i : Fin 20) =>
        indexSix ((triplesSix i).image σ)) = permutationEdgeMaps := by
  apply List.ext_getElem
  · simp only [List.length_map, permutationList_length, permutationEdgeMaps_length]
  · intro k hk hk'
    have hk720 : k < 720 := by
      simpa only [List.length_map, permutationList_length] using hk
    funext i
    have hkmap : k < (permutationPackedRows.map packedPermutationEdgeMap).length := by
      simpa only [permutationEdgeMaps] using hk'
    change _ = ((permutationPackedRows.map packedPermutationEdgeMap)[k]'hkmap) i
    rw [List.getElem_map]
    have h := permutationEdgeMapAt_correct ⟨k, hk720⟩ i
    simpa only [enumeratedPermutation, permutationEdgeMapAt, permutationPackedRowAt,
      List.get_eq_getElem, List.getElem_map] using h

end SingleSpectrum.C5Certificate
