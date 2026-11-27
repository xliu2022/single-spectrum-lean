/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Block2Data
public import SingleSpectrum.Certificate.C5.IntegerTables
public import Mathlib.Tactic.FinCases

/-! # Exact integer Gram certificate, block 2

The balanced integer lookup tables are elaborated in the separate data
module. All identities below are checked by the kernel on their entries.
Each row is verified separately to bound reduction memory.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block2
open scoped BigOperators

private theorem gram_row_0 : ∀ j : Fin 64,
    gram 0 j = ∑ t : Fin 31, factor t 0 * factor t j := by decide +kernel

private theorem gram_row_1 : ∀ j : Fin 64,
    gram 1 j = ∑ t : Fin 31, factor t 1 * factor t j := by decide +kernel

private theorem gram_row_2 : ∀ j : Fin 64,
    gram 2 j = ∑ t : Fin 31, factor t 2 * factor t j := by decide +kernel

private theorem gram_row_3 : ∀ j : Fin 64,
    gram 3 j = ∑ t : Fin 31, factor t 3 * factor t j := by decide +kernel

private theorem gram_row_4 : ∀ j : Fin 64,
    gram 4 j = ∑ t : Fin 31, factor t 4 * factor t j := by decide +kernel

private theorem gram_row_5 : ∀ j : Fin 64,
    gram 5 j = ∑ t : Fin 31, factor t 5 * factor t j := by decide +kernel

private theorem gram_row_6 : ∀ j : Fin 64,
    gram 6 j = ∑ t : Fin 31, factor t 6 * factor t j := by decide +kernel

private theorem gram_row_7 : ∀ j : Fin 64,
    gram 7 j = ∑ t : Fin 31, factor t 7 * factor t j := by decide +kernel

private theorem gram_row_8 : ∀ j : Fin 64,
    gram 8 j = ∑ t : Fin 31, factor t 8 * factor t j := by decide +kernel

private theorem gram_row_9 : ∀ j : Fin 64,
    gram 9 j = ∑ t : Fin 31, factor t 9 * factor t j := by decide +kernel

private theorem gram_row_10 : ∀ j : Fin 64,
    gram 10 j = ∑ t : Fin 31, factor t 10 * factor t j := by decide +kernel

private theorem gram_row_11 : ∀ j : Fin 64,
    gram 11 j = ∑ t : Fin 31, factor t 11 * factor t j := by decide +kernel

private theorem gram_row_12 : ∀ j : Fin 64,
    gram 12 j = ∑ t : Fin 31, factor t 12 * factor t j := by decide +kernel

private theorem gram_row_13 : ∀ j : Fin 64,
    gram 13 j = ∑ t : Fin 31, factor t 13 * factor t j := by decide +kernel

private theorem gram_row_14 : ∀ j : Fin 64,
    gram 14 j = ∑ t : Fin 31, factor t 14 * factor t j := by decide +kernel

private theorem gram_row_15 : ∀ j : Fin 64,
    gram 15 j = ∑ t : Fin 31, factor t 15 * factor t j := by decide +kernel

private theorem gram_row_16 : ∀ j : Fin 64,
    gram 16 j = ∑ t : Fin 31, factor t 16 * factor t j := by decide +kernel

private theorem gram_row_17 : ∀ j : Fin 64,
    gram 17 j = ∑ t : Fin 31, factor t 17 * factor t j := by decide +kernel

private theorem gram_row_18 : ∀ j : Fin 64,
    gram 18 j = ∑ t : Fin 31, factor t 18 * factor t j := by decide +kernel

private theorem gram_row_19 : ∀ j : Fin 64,
    gram 19 j = ∑ t : Fin 31, factor t 19 * factor t j := by decide +kernel

private theorem gram_row_20 : ∀ j : Fin 64,
    gram 20 j = ∑ t : Fin 31, factor t 20 * factor t j := by decide +kernel

private theorem gram_row_21 : ∀ j : Fin 64,
    gram 21 j = ∑ t : Fin 31, factor t 21 * factor t j := by decide +kernel

private theorem gram_row_22 : ∀ j : Fin 64,
    gram 22 j = ∑ t : Fin 31, factor t 22 * factor t j := by decide +kernel

private theorem gram_row_23 : ∀ j : Fin 64,
    gram 23 j = ∑ t : Fin 31, factor t 23 * factor t j := by decide +kernel

private theorem gram_row_24 : ∀ j : Fin 64,
    gram 24 j = ∑ t : Fin 31, factor t 24 * factor t j := by decide +kernel

private theorem gram_row_25 : ∀ j : Fin 64,
    gram 25 j = ∑ t : Fin 31, factor t 25 * factor t j := by decide +kernel

private theorem gram_row_26 : ∀ j : Fin 64,
    gram 26 j = ∑ t : Fin 31, factor t 26 * factor t j := by decide +kernel

private theorem gram_row_27 : ∀ j : Fin 64,
    gram 27 j = ∑ t : Fin 31, factor t 27 * factor t j := by decide +kernel

private theorem gram_row_28 : ∀ j : Fin 64,
    gram 28 j = ∑ t : Fin 31, factor t 28 * factor t j := by decide +kernel

private theorem gram_row_29 : ∀ j : Fin 64,
    gram 29 j = ∑ t : Fin 31, factor t 29 * factor t j := by decide +kernel

private theorem gram_row_30 : ∀ j : Fin 64,
    gram 30 j = ∑ t : Fin 31, factor t 30 * factor t j := by decide +kernel

private theorem gram_row_31 : ∀ j : Fin 64,
    gram 31 j = ∑ t : Fin 31, factor t 31 * factor t j := by decide +kernel

private theorem gram_row_32 : ∀ j : Fin 64,
    gram 32 j = ∑ t : Fin 31, factor t 32 * factor t j := by decide +kernel

private theorem gram_row_33 : ∀ j : Fin 64,
    gram 33 j = ∑ t : Fin 31, factor t 33 * factor t j := by decide +kernel

private theorem gram_row_34 : ∀ j : Fin 64,
    gram 34 j = ∑ t : Fin 31, factor t 34 * factor t j := by decide +kernel

private theorem gram_row_35 : ∀ j : Fin 64,
    gram 35 j = ∑ t : Fin 31, factor t 35 * factor t j := by decide +kernel

private theorem gram_row_36 : ∀ j : Fin 64,
    gram 36 j = ∑ t : Fin 31, factor t 36 * factor t j := by decide +kernel

private theorem gram_row_37 : ∀ j : Fin 64,
    gram 37 j = ∑ t : Fin 31, factor t 37 * factor t j := by decide +kernel

private theorem gram_row_38 : ∀ j : Fin 64,
    gram 38 j = ∑ t : Fin 31, factor t 38 * factor t j := by decide +kernel

private theorem gram_row_39 : ∀ j : Fin 64,
    gram 39 j = ∑ t : Fin 31, factor t 39 * factor t j := by decide +kernel

private theorem gram_row_40 : ∀ j : Fin 64,
    gram 40 j = ∑ t : Fin 31, factor t 40 * factor t j := by decide +kernel

private theorem gram_row_41 : ∀ j : Fin 64,
    gram 41 j = ∑ t : Fin 31, factor t 41 * factor t j := by decide +kernel

private theorem gram_row_42 : ∀ j : Fin 64,
    gram 42 j = ∑ t : Fin 31, factor t 42 * factor t j := by decide +kernel

private theorem gram_row_43 : ∀ j : Fin 64,
    gram 43 j = ∑ t : Fin 31, factor t 43 * factor t j := by decide +kernel

private theorem gram_row_44 : ∀ j : Fin 64,
    gram 44 j = ∑ t : Fin 31, factor t 44 * factor t j := by decide +kernel

private theorem gram_row_45 : ∀ j : Fin 64,
    gram 45 j = ∑ t : Fin 31, factor t 45 * factor t j := by decide +kernel

private theorem gram_row_46 : ∀ j : Fin 64,
    gram 46 j = ∑ t : Fin 31, factor t 46 * factor t j := by decide +kernel

private theorem gram_row_47 : ∀ j : Fin 64,
    gram 47 j = ∑ t : Fin 31, factor t 47 * factor t j := by decide +kernel

private theorem gram_row_48 : ∀ j : Fin 64,
    gram 48 j = ∑ t : Fin 31, factor t 48 * factor t j := by decide +kernel

private theorem gram_row_49 : ∀ j : Fin 64,
    gram 49 j = ∑ t : Fin 31, factor t 49 * factor t j := by decide +kernel

private theorem gram_row_50 : ∀ j : Fin 64,
    gram 50 j = ∑ t : Fin 31, factor t 50 * factor t j := by decide +kernel

private theorem gram_row_51 : ∀ j : Fin 64,
    gram 51 j = ∑ t : Fin 31, factor t 51 * factor t j := by decide +kernel

private theorem gram_row_52 : ∀ j : Fin 64,
    gram 52 j = ∑ t : Fin 31, factor t 52 * factor t j := by decide +kernel

private theorem gram_row_53 : ∀ j : Fin 64,
    gram 53 j = ∑ t : Fin 31, factor t 53 * factor t j := by decide +kernel

private theorem gram_row_54 : ∀ j : Fin 64,
    gram 54 j = ∑ t : Fin 31, factor t 54 * factor t j := by decide +kernel

private theorem gram_row_55 : ∀ j : Fin 64,
    gram 55 j = ∑ t : Fin 31, factor t 55 * factor t j := by decide +kernel

private theorem gram_row_56 : ∀ j : Fin 64,
    gram 56 j = ∑ t : Fin 31, factor t 56 * factor t j := by decide +kernel

private theorem gram_row_57 : ∀ j : Fin 64,
    gram 57 j = ∑ t : Fin 31, factor t 57 * factor t j := by decide +kernel

private theorem gram_row_58 : ∀ j : Fin 64,
    gram 58 j = ∑ t : Fin 31, factor t 58 * factor t j := by decide +kernel

private theorem gram_row_59 : ∀ j : Fin 64,
    gram 59 j = ∑ t : Fin 31, factor t 59 * factor t j := by decide +kernel

private theorem gram_row_60 : ∀ j : Fin 64,
    gram 60 j = ∑ t : Fin 31, factor t 60 * factor t j := by decide +kernel

private theorem gram_row_61 : ∀ j : Fin 64,
    gram 61 j = ∑ t : Fin 31, factor t 61 * factor t j := by decide +kernel

private theorem gram_row_62 : ∀ j : Fin 64,
    gram 62 j = ∑ t : Fin 31, factor t 62 * factor t j := by decide +kernel

private theorem gram_row_63 : ∀ j : Fin 64,
    gram 63 j = ∑ t : Fin 31, factor t 63 * factor t j := by decide +kernel

theorem gram_correct : ∀ i j : Fin 64,
    gram i j = ∑ t : Fin 31, factor t i * factor t j := by
  intro i
  fin_cases i
  · exact gram_row_0
  · exact gram_row_1
  · exact gram_row_2
  · exact gram_row_3
  · exact gram_row_4
  · exact gram_row_5
  · exact gram_row_6
  · exact gram_row_7
  · exact gram_row_8
  · exact gram_row_9
  · exact gram_row_10
  · exact gram_row_11
  · exact gram_row_12
  · exact gram_row_13
  · exact gram_row_14
  · exact gram_row_15
  · exact gram_row_16
  · exact gram_row_17
  · exact gram_row_18
  · exact gram_row_19
  · exact gram_row_20
  · exact gram_row_21
  · exact gram_row_22
  · exact gram_row_23
  · exact gram_row_24
  · exact gram_row_25
  · exact gram_row_26
  · exact gram_row_27
  · exact gram_row_28
  · exact gram_row_29
  · exact gram_row_30
  · exact gram_row_31
  · exact gram_row_32
  · exact gram_row_33
  · exact gram_row_34
  · exact gram_row_35
  · exact gram_row_36
  · exact gram_row_37
  · exact gram_row_38
  · exact gram_row_39
  · exact gram_row_40
  · exact gram_row_41
  · exact gram_row_42
  · exact gram_row_43
  · exact gram_row_44
  · exact gram_row_45
  · exact gram_row_46
  · exact gram_row_47
  · exact gram_row_48
  · exact gram_row_49
  · exact gram_row_50
  · exact gram_row_51
  · exact gram_row_52
  · exact gram_row_53
  · exact gram_row_54
  · exact gram_row_55
  · exact gram_row_56
  · exact gram_row_57
  · exact gram_row_58
  · exact gram_row_59
  · exact gram_row_60
  · exact gram_row_61
  · exact gram_row_62
  · exact gram_row_63

private theorem matrix_row_0 : ∀ j : Fin 64,
    matrix 0 j = 1 * ∑ a : Fin 24,
      gram (action a 0) (action a j) := by decide +kernel

private theorem matrix_row_1 : ∀ j : Fin 64,
    matrix 1 j = 1 * ∑ a : Fin 24,
      gram (action a 1) (action a j) := by decide +kernel

private theorem matrix_row_2 : ∀ j : Fin 64,
    matrix 2 j = 1 * ∑ a : Fin 24,
      gram (action a 2) (action a j) := by decide +kernel

private theorem matrix_row_3 : ∀ j : Fin 64,
    matrix 3 j = 1 * ∑ a : Fin 24,
      gram (action a 3) (action a j) := by decide +kernel

private theorem matrix_row_4 : ∀ j : Fin 64,
    matrix 4 j = 1 * ∑ a : Fin 24,
      gram (action a 4) (action a j) := by decide +kernel

private theorem matrix_row_5 : ∀ j : Fin 64,
    matrix 5 j = 1 * ∑ a : Fin 24,
      gram (action a 5) (action a j) := by decide +kernel

private theorem matrix_row_6 : ∀ j : Fin 64,
    matrix 6 j = 1 * ∑ a : Fin 24,
      gram (action a 6) (action a j) := by decide +kernel

private theorem matrix_row_7 : ∀ j : Fin 64,
    matrix 7 j = 1 * ∑ a : Fin 24,
      gram (action a 7) (action a j) := by decide +kernel

private theorem matrix_row_8 : ∀ j : Fin 64,
    matrix 8 j = 1 * ∑ a : Fin 24,
      gram (action a 8) (action a j) := by decide +kernel

private theorem matrix_row_9 : ∀ j : Fin 64,
    matrix 9 j = 1 * ∑ a : Fin 24,
      gram (action a 9) (action a j) := by decide +kernel

private theorem matrix_row_10 : ∀ j : Fin 64,
    matrix 10 j = 1 * ∑ a : Fin 24,
      gram (action a 10) (action a j) := by decide +kernel

private theorem matrix_row_11 : ∀ j : Fin 64,
    matrix 11 j = 1 * ∑ a : Fin 24,
      gram (action a 11) (action a j) := by decide +kernel

private theorem matrix_row_12 : ∀ j : Fin 64,
    matrix 12 j = 1 * ∑ a : Fin 24,
      gram (action a 12) (action a j) := by decide +kernel

private theorem matrix_row_13 : ∀ j : Fin 64,
    matrix 13 j = 1 * ∑ a : Fin 24,
      gram (action a 13) (action a j) := by decide +kernel

private theorem matrix_row_14 : ∀ j : Fin 64,
    matrix 14 j = 1 * ∑ a : Fin 24,
      gram (action a 14) (action a j) := by decide +kernel

private theorem matrix_row_15 : ∀ j : Fin 64,
    matrix 15 j = 1 * ∑ a : Fin 24,
      gram (action a 15) (action a j) := by decide +kernel

private theorem matrix_row_16 : ∀ j : Fin 64,
    matrix 16 j = 1 * ∑ a : Fin 24,
      gram (action a 16) (action a j) := by decide +kernel

private theorem matrix_row_17 : ∀ j : Fin 64,
    matrix 17 j = 1 * ∑ a : Fin 24,
      gram (action a 17) (action a j) := by decide +kernel

private theorem matrix_row_18 : ∀ j : Fin 64,
    matrix 18 j = 1 * ∑ a : Fin 24,
      gram (action a 18) (action a j) := by decide +kernel

private theorem matrix_row_19 : ∀ j : Fin 64,
    matrix 19 j = 1 * ∑ a : Fin 24,
      gram (action a 19) (action a j) := by decide +kernel

private theorem matrix_row_20 : ∀ j : Fin 64,
    matrix 20 j = 1 * ∑ a : Fin 24,
      gram (action a 20) (action a j) := by decide +kernel

private theorem matrix_row_21 : ∀ j : Fin 64,
    matrix 21 j = 1 * ∑ a : Fin 24,
      gram (action a 21) (action a j) := by decide +kernel

private theorem matrix_row_22 : ∀ j : Fin 64,
    matrix 22 j = 1 * ∑ a : Fin 24,
      gram (action a 22) (action a j) := by decide +kernel

private theorem matrix_row_23 : ∀ j : Fin 64,
    matrix 23 j = 1 * ∑ a : Fin 24,
      gram (action a 23) (action a j) := by decide +kernel

private theorem matrix_row_24 : ∀ j : Fin 64,
    matrix 24 j = 1 * ∑ a : Fin 24,
      gram (action a 24) (action a j) := by decide +kernel

private theorem matrix_row_25 : ∀ j : Fin 64,
    matrix 25 j = 1 * ∑ a : Fin 24,
      gram (action a 25) (action a j) := by decide +kernel

private theorem matrix_row_26 : ∀ j : Fin 64,
    matrix 26 j = 1 * ∑ a : Fin 24,
      gram (action a 26) (action a j) := by decide +kernel

private theorem matrix_row_27 : ∀ j : Fin 64,
    matrix 27 j = 1 * ∑ a : Fin 24,
      gram (action a 27) (action a j) := by decide +kernel

private theorem matrix_row_28 : ∀ j : Fin 64,
    matrix 28 j = 1 * ∑ a : Fin 24,
      gram (action a 28) (action a j) := by decide +kernel

private theorem matrix_row_29 : ∀ j : Fin 64,
    matrix 29 j = 1 * ∑ a : Fin 24,
      gram (action a 29) (action a j) := by decide +kernel

private theorem matrix_row_30 : ∀ j : Fin 64,
    matrix 30 j = 1 * ∑ a : Fin 24,
      gram (action a 30) (action a j) := by decide +kernel

private theorem matrix_row_31 : ∀ j : Fin 64,
    matrix 31 j = 1 * ∑ a : Fin 24,
      gram (action a 31) (action a j) := by decide +kernel

private theorem matrix_row_32 : ∀ j : Fin 64,
    matrix 32 j = 1 * ∑ a : Fin 24,
      gram (action a 32) (action a j) := by decide +kernel

private theorem matrix_row_33 : ∀ j : Fin 64,
    matrix 33 j = 1 * ∑ a : Fin 24,
      gram (action a 33) (action a j) := by decide +kernel

private theorem matrix_row_34 : ∀ j : Fin 64,
    matrix 34 j = 1 * ∑ a : Fin 24,
      gram (action a 34) (action a j) := by decide +kernel

private theorem matrix_row_35 : ∀ j : Fin 64,
    matrix 35 j = 1 * ∑ a : Fin 24,
      gram (action a 35) (action a j) := by decide +kernel

private theorem matrix_row_36 : ∀ j : Fin 64,
    matrix 36 j = 1 * ∑ a : Fin 24,
      gram (action a 36) (action a j) := by decide +kernel

private theorem matrix_row_37 : ∀ j : Fin 64,
    matrix 37 j = 1 * ∑ a : Fin 24,
      gram (action a 37) (action a j) := by decide +kernel

private theorem matrix_row_38 : ∀ j : Fin 64,
    matrix 38 j = 1 * ∑ a : Fin 24,
      gram (action a 38) (action a j) := by decide +kernel

private theorem matrix_row_39 : ∀ j : Fin 64,
    matrix 39 j = 1 * ∑ a : Fin 24,
      gram (action a 39) (action a j) := by decide +kernel

private theorem matrix_row_40 : ∀ j : Fin 64,
    matrix 40 j = 1 * ∑ a : Fin 24,
      gram (action a 40) (action a j) := by decide +kernel

private theorem matrix_row_41 : ∀ j : Fin 64,
    matrix 41 j = 1 * ∑ a : Fin 24,
      gram (action a 41) (action a j) := by decide +kernel

private theorem matrix_row_42 : ∀ j : Fin 64,
    matrix 42 j = 1 * ∑ a : Fin 24,
      gram (action a 42) (action a j) := by decide +kernel

private theorem matrix_row_43 : ∀ j : Fin 64,
    matrix 43 j = 1 * ∑ a : Fin 24,
      gram (action a 43) (action a j) := by decide +kernel

private theorem matrix_row_44 : ∀ j : Fin 64,
    matrix 44 j = 1 * ∑ a : Fin 24,
      gram (action a 44) (action a j) := by decide +kernel

private theorem matrix_row_45 : ∀ j : Fin 64,
    matrix 45 j = 1 * ∑ a : Fin 24,
      gram (action a 45) (action a j) := by decide +kernel

private theorem matrix_row_46 : ∀ j : Fin 64,
    matrix 46 j = 1 * ∑ a : Fin 24,
      gram (action a 46) (action a j) := by decide +kernel

private theorem matrix_row_47 : ∀ j : Fin 64,
    matrix 47 j = 1 * ∑ a : Fin 24,
      gram (action a 47) (action a j) := by decide +kernel

private theorem matrix_row_48 : ∀ j : Fin 64,
    matrix 48 j = 1 * ∑ a : Fin 24,
      gram (action a 48) (action a j) := by decide +kernel

private theorem matrix_row_49 : ∀ j : Fin 64,
    matrix 49 j = 1 * ∑ a : Fin 24,
      gram (action a 49) (action a j) := by decide +kernel

private theorem matrix_row_50 : ∀ j : Fin 64,
    matrix 50 j = 1 * ∑ a : Fin 24,
      gram (action a 50) (action a j) := by decide +kernel

private theorem matrix_row_51 : ∀ j : Fin 64,
    matrix 51 j = 1 * ∑ a : Fin 24,
      gram (action a 51) (action a j) := by decide +kernel

private theorem matrix_row_52 : ∀ j : Fin 64,
    matrix 52 j = 1 * ∑ a : Fin 24,
      gram (action a 52) (action a j) := by decide +kernel

private theorem matrix_row_53 : ∀ j : Fin 64,
    matrix 53 j = 1 * ∑ a : Fin 24,
      gram (action a 53) (action a j) := by decide +kernel

private theorem matrix_row_54 : ∀ j : Fin 64,
    matrix 54 j = 1 * ∑ a : Fin 24,
      gram (action a 54) (action a j) := by decide +kernel

private theorem matrix_row_55 : ∀ j : Fin 64,
    matrix 55 j = 1 * ∑ a : Fin 24,
      gram (action a 55) (action a j) := by decide +kernel

private theorem matrix_row_56 : ∀ j : Fin 64,
    matrix 56 j = 1 * ∑ a : Fin 24,
      gram (action a 56) (action a j) := by decide +kernel

private theorem matrix_row_57 : ∀ j : Fin 64,
    matrix 57 j = 1 * ∑ a : Fin 24,
      gram (action a 57) (action a j) := by decide +kernel

private theorem matrix_row_58 : ∀ j : Fin 64,
    matrix 58 j = 1 * ∑ a : Fin 24,
      gram (action a 58) (action a j) := by decide +kernel

private theorem matrix_row_59 : ∀ j : Fin 64,
    matrix 59 j = 1 * ∑ a : Fin 24,
      gram (action a 59) (action a j) := by decide +kernel

private theorem matrix_row_60 : ∀ j : Fin 64,
    matrix 60 j = 1 * ∑ a : Fin 24,
      gram (action a 60) (action a j) := by decide +kernel

private theorem matrix_row_61 : ∀ j : Fin 64,
    matrix 61 j = 1 * ∑ a : Fin 24,
      gram (action a 61) (action a j) := by decide +kernel

private theorem matrix_row_62 : ∀ j : Fin 64,
    matrix 62 j = 1 * ∑ a : Fin 24,
      gram (action a 62) (action a j) := by decide +kernel

private theorem matrix_row_63 : ∀ j : Fin 64,
    matrix 63 j = 1 * ∑ a : Fin 24,
      gram (action a 63) (action a j) := by decide +kernel

theorem matrix_correct : ∀ i j : Fin 64,
    matrix i j = 1 * ∑ a : Fin 24, gram (action a i) (action a j) := by
  intro i
  fin_cases i
  · exact matrix_row_0
  · exact matrix_row_1
  · exact matrix_row_2
  · exact matrix_row_3
  · exact matrix_row_4
  · exact matrix_row_5
  · exact matrix_row_6
  · exact matrix_row_7
  · exact matrix_row_8
  · exact matrix_row_9
  · exact matrix_row_10
  · exact matrix_row_11
  · exact matrix_row_12
  · exact matrix_row_13
  · exact matrix_row_14
  · exact matrix_row_15
  · exact matrix_row_16
  · exact matrix_row_17
  · exact matrix_row_18
  · exact matrix_row_19
  · exact matrix_row_20
  · exact matrix_row_21
  · exact matrix_row_22
  · exact matrix_row_23
  · exact matrix_row_24
  · exact matrix_row_25
  · exact matrix_row_26
  · exact matrix_row_27
  · exact matrix_row_28
  · exact matrix_row_29
  · exact matrix_row_30
  · exact matrix_row_31
  · exact matrix_row_32
  · exact matrix_row_33
  · exact matrix_row_34
  · exact matrix_row_35
  · exact matrix_row_36
  · exact matrix_row_37
  · exact matrix_row_38
  · exact matrix_row_39
  · exact matrix_row_40
  · exact matrix_row_41
  · exact matrix_row_42
  · exact matrix_row_43
  · exact matrix_row_44
  · exact matrix_row_45
  · exact matrix_row_46
  · exact matrix_row_47
  · exact matrix_row_48
  · exact matrix_row_49
  · exact matrix_row_50
  · exact matrix_row_51
  · exact matrix_row_52
  · exact matrix_row_53
  · exact matrix_row_54
  · exact matrix_row_55
  · exact matrix_row_56
  · exact matrix_row_57
  · exact matrix_row_58
  · exact matrix_row_59
  · exact matrix_row_60
  · exact matrix_row_61
  · exact matrix_row_62
  · exact matrix_row_63

def flagIndex : Fin 64 → Option (Fin 64) :=
  ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 10, some 11, some 12, some 13, some 14, some 15, some 16, some 17, some 18, some 19, some 20, some 21, some 22, some 23, some 24, some 25, some 26, some 27, some 28, some 29, some 30, some 31, some 32, some 33, some 34, some 35, some 36, some 37, some 38, some 39, some 40, some 41, some 42, some 43, some 44, some 45, some 46, some 47, some 48, some 49, some 50, some 51, some 52, some 53, some 54, some 55, some 56, some 57, some 58, some 59, some 60, some 61, some 62, some 63]

def kernel (i j : Fin 64) : ℤ :=
  match flagIndex i, flagIndex j with
  | some a, some b => matrix a b
  | _, _ => 0

def fullFactor (a : Fin 24) (t : Fin 31) (i : Fin 64) : ℤ :=
  match flagIndex i with
  | some j => factor t (action a j)
  | none => 0

theorem kernel_gram (i j : Fin 64) :
    kernel i j = ∑ a : Fin 24, ∑ t : Fin 31,
      (1 : ℤ) * fullFactor a t i * fullFactor a t j := by
  cases hi : flagIndex i <;> cases hj : flagIndex j <;>
    simp only [kernel, fullFactor, hi, hj, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [matrix_correct]
  simp only [gram_correct, Finset.mul_sum, mul_assoc]

end SingleSpectrum.C5Certificate.Block2
