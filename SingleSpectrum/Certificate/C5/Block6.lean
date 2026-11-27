/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Block6Data
public import SingleSpectrum.Certificate.C5.IntegerTables
public import Mathlib.Tactic.FinCases

/-! # Exact integer Gram certificate, block 6

The balanced integer lookup tables are elaborated in the separate data
module. All identities below are checked by the kernel on their entries.
Each row is verified separately to bound reduction memory.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block6
open scoped BigOperators

private theorem gram_row_0 : ∀ j : Fin 30,
    gram 0 j = ∑ t : Fin 10, factor t 0 * factor t j := by decide +kernel

private theorem gram_row_1 : ∀ j : Fin 30,
    gram 1 j = ∑ t : Fin 10, factor t 1 * factor t j := by decide +kernel

private theorem gram_row_2 : ∀ j : Fin 30,
    gram 2 j = ∑ t : Fin 10, factor t 2 * factor t j := by decide +kernel

private theorem gram_row_3 : ∀ j : Fin 30,
    gram 3 j = ∑ t : Fin 10, factor t 3 * factor t j := by decide +kernel

private theorem gram_row_4 : ∀ j : Fin 30,
    gram 4 j = ∑ t : Fin 10, factor t 4 * factor t j := by decide +kernel

private theorem gram_row_5 : ∀ j : Fin 30,
    gram 5 j = ∑ t : Fin 10, factor t 5 * factor t j := by decide +kernel

private theorem gram_row_6 : ∀ j : Fin 30,
    gram 6 j = ∑ t : Fin 10, factor t 6 * factor t j := by decide +kernel

private theorem gram_row_7 : ∀ j : Fin 30,
    gram 7 j = ∑ t : Fin 10, factor t 7 * factor t j := by decide +kernel

private theorem gram_row_8 : ∀ j : Fin 30,
    gram 8 j = ∑ t : Fin 10, factor t 8 * factor t j := by decide +kernel

private theorem gram_row_9 : ∀ j : Fin 30,
    gram 9 j = ∑ t : Fin 10, factor t 9 * factor t j := by decide +kernel

private theorem gram_row_10 : ∀ j : Fin 30,
    gram 10 j = ∑ t : Fin 10, factor t 10 * factor t j := by decide +kernel

private theorem gram_row_11 : ∀ j : Fin 30,
    gram 11 j = ∑ t : Fin 10, factor t 11 * factor t j := by decide +kernel

private theorem gram_row_12 : ∀ j : Fin 30,
    gram 12 j = ∑ t : Fin 10, factor t 12 * factor t j := by decide +kernel

private theorem gram_row_13 : ∀ j : Fin 30,
    gram 13 j = ∑ t : Fin 10, factor t 13 * factor t j := by decide +kernel

private theorem gram_row_14 : ∀ j : Fin 30,
    gram 14 j = ∑ t : Fin 10, factor t 14 * factor t j := by decide +kernel

private theorem gram_row_15 : ∀ j : Fin 30,
    gram 15 j = ∑ t : Fin 10, factor t 15 * factor t j := by decide +kernel

private theorem gram_row_16 : ∀ j : Fin 30,
    gram 16 j = ∑ t : Fin 10, factor t 16 * factor t j := by decide +kernel

private theorem gram_row_17 : ∀ j : Fin 30,
    gram 17 j = ∑ t : Fin 10, factor t 17 * factor t j := by decide +kernel

private theorem gram_row_18 : ∀ j : Fin 30,
    gram 18 j = ∑ t : Fin 10, factor t 18 * factor t j := by decide +kernel

private theorem gram_row_19 : ∀ j : Fin 30,
    gram 19 j = ∑ t : Fin 10, factor t 19 * factor t j := by decide +kernel

private theorem gram_row_20 : ∀ j : Fin 30,
    gram 20 j = ∑ t : Fin 10, factor t 20 * factor t j := by decide +kernel

private theorem gram_row_21 : ∀ j : Fin 30,
    gram 21 j = ∑ t : Fin 10, factor t 21 * factor t j := by decide +kernel

private theorem gram_row_22 : ∀ j : Fin 30,
    gram 22 j = ∑ t : Fin 10, factor t 22 * factor t j := by decide +kernel

private theorem gram_row_23 : ∀ j : Fin 30,
    gram 23 j = ∑ t : Fin 10, factor t 23 * factor t j := by decide +kernel

private theorem gram_row_24 : ∀ j : Fin 30,
    gram 24 j = ∑ t : Fin 10, factor t 24 * factor t j := by decide +kernel

private theorem gram_row_25 : ∀ j : Fin 30,
    gram 25 j = ∑ t : Fin 10, factor t 25 * factor t j := by decide +kernel

private theorem gram_row_26 : ∀ j : Fin 30,
    gram 26 j = ∑ t : Fin 10, factor t 26 * factor t j := by decide +kernel

private theorem gram_row_27 : ∀ j : Fin 30,
    gram 27 j = ∑ t : Fin 10, factor t 27 * factor t j := by decide +kernel

private theorem gram_row_28 : ∀ j : Fin 30,
    gram 28 j = ∑ t : Fin 10, factor t 28 * factor t j := by decide +kernel

private theorem gram_row_29 : ∀ j : Fin 30,
    gram 29 j = ∑ t : Fin 10, factor t 29 * factor t j := by decide +kernel

theorem gram_correct : ∀ i j : Fin 30,
    gram i j = ∑ t : Fin 10, factor t i * factor t j := by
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

private theorem matrix_row_0 : ∀ j : Fin 30,
    matrix 0 j = 1 * ∑ a : Fin 24,
      gram (action a 0) (action a j) := by decide +kernel

private theorem matrix_row_1 : ∀ j : Fin 30,
    matrix 1 j = 1 * ∑ a : Fin 24,
      gram (action a 1) (action a j) := by decide +kernel

private theorem matrix_row_2 : ∀ j : Fin 30,
    matrix 2 j = 1 * ∑ a : Fin 24,
      gram (action a 2) (action a j) := by decide +kernel

private theorem matrix_row_3 : ∀ j : Fin 30,
    matrix 3 j = 1 * ∑ a : Fin 24,
      gram (action a 3) (action a j) := by decide +kernel

private theorem matrix_row_4 : ∀ j : Fin 30,
    matrix 4 j = 1 * ∑ a : Fin 24,
      gram (action a 4) (action a j) := by decide +kernel

private theorem matrix_row_5 : ∀ j : Fin 30,
    matrix 5 j = 1 * ∑ a : Fin 24,
      gram (action a 5) (action a j) := by decide +kernel

private theorem matrix_row_6 : ∀ j : Fin 30,
    matrix 6 j = 1 * ∑ a : Fin 24,
      gram (action a 6) (action a j) := by decide +kernel

private theorem matrix_row_7 : ∀ j : Fin 30,
    matrix 7 j = 1 * ∑ a : Fin 24,
      gram (action a 7) (action a j) := by decide +kernel

private theorem matrix_row_8 : ∀ j : Fin 30,
    matrix 8 j = 1 * ∑ a : Fin 24,
      gram (action a 8) (action a j) := by decide +kernel

private theorem matrix_row_9 : ∀ j : Fin 30,
    matrix 9 j = 1 * ∑ a : Fin 24,
      gram (action a 9) (action a j) := by decide +kernel

private theorem matrix_row_10 : ∀ j : Fin 30,
    matrix 10 j = 1 * ∑ a : Fin 24,
      gram (action a 10) (action a j) := by decide +kernel

private theorem matrix_row_11 : ∀ j : Fin 30,
    matrix 11 j = 1 * ∑ a : Fin 24,
      gram (action a 11) (action a j) := by decide +kernel

private theorem matrix_row_12 : ∀ j : Fin 30,
    matrix 12 j = 1 * ∑ a : Fin 24,
      gram (action a 12) (action a j) := by decide +kernel

private theorem matrix_row_13 : ∀ j : Fin 30,
    matrix 13 j = 1 * ∑ a : Fin 24,
      gram (action a 13) (action a j) := by decide +kernel

private theorem matrix_row_14 : ∀ j : Fin 30,
    matrix 14 j = 1 * ∑ a : Fin 24,
      gram (action a 14) (action a j) := by decide +kernel

private theorem matrix_row_15 : ∀ j : Fin 30,
    matrix 15 j = 1 * ∑ a : Fin 24,
      gram (action a 15) (action a j) := by decide +kernel

private theorem matrix_row_16 : ∀ j : Fin 30,
    matrix 16 j = 1 * ∑ a : Fin 24,
      gram (action a 16) (action a j) := by decide +kernel

private theorem matrix_row_17 : ∀ j : Fin 30,
    matrix 17 j = 1 * ∑ a : Fin 24,
      gram (action a 17) (action a j) := by decide +kernel

private theorem matrix_row_18 : ∀ j : Fin 30,
    matrix 18 j = 1 * ∑ a : Fin 24,
      gram (action a 18) (action a j) := by decide +kernel

private theorem matrix_row_19 : ∀ j : Fin 30,
    matrix 19 j = 1 * ∑ a : Fin 24,
      gram (action a 19) (action a j) := by decide +kernel

private theorem matrix_row_20 : ∀ j : Fin 30,
    matrix 20 j = 1 * ∑ a : Fin 24,
      gram (action a 20) (action a j) := by decide +kernel

private theorem matrix_row_21 : ∀ j : Fin 30,
    matrix 21 j = 1 * ∑ a : Fin 24,
      gram (action a 21) (action a j) := by decide +kernel

private theorem matrix_row_22 : ∀ j : Fin 30,
    matrix 22 j = 1 * ∑ a : Fin 24,
      gram (action a 22) (action a j) := by decide +kernel

private theorem matrix_row_23 : ∀ j : Fin 30,
    matrix 23 j = 1 * ∑ a : Fin 24,
      gram (action a 23) (action a j) := by decide +kernel

private theorem matrix_row_24 : ∀ j : Fin 30,
    matrix 24 j = 1 * ∑ a : Fin 24,
      gram (action a 24) (action a j) := by decide +kernel

private theorem matrix_row_25 : ∀ j : Fin 30,
    matrix 25 j = 1 * ∑ a : Fin 24,
      gram (action a 25) (action a j) := by decide +kernel

private theorem matrix_row_26 : ∀ j : Fin 30,
    matrix 26 j = 1 * ∑ a : Fin 24,
      gram (action a 26) (action a j) := by decide +kernel

private theorem matrix_row_27 : ∀ j : Fin 30,
    matrix 27 j = 1 * ∑ a : Fin 24,
      gram (action a 27) (action a j) := by decide +kernel

private theorem matrix_row_28 : ∀ j : Fin 30,
    matrix 28 j = 1 * ∑ a : Fin 24,
      gram (action a 28) (action a j) := by decide +kernel

private theorem matrix_row_29 : ∀ j : Fin 30,
    matrix 29 j = 1 * ∑ a : Fin 24,
      gram (action a 29) (action a j) := by decide +kernel

theorem matrix_correct : ∀ i j : Fin 30,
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

def flagIndex : Fin 64 → Option (Fin 30) :=
  ![some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9, some 10, some 11, some 12, none, none, none, some 13, some 14, some 15, none, some 16, some 17, none, none, some 18, some 19, none, none, none, none, none, none, some 20, some 21, some 22, none, some 23, none, some 24, none, some 25, none, some 26, none, none, none, none, none, some 27, none, none, none, some 28, none, none, none, some 29, none, none, none, none, none, none, none]

def kernel (i j : Fin 64) : ℤ :=
  match flagIndex i, flagIndex j with
  | some a, some b => matrix a b
  | _, _ => 0

def fullFactor (a : Fin 24) (t : Fin 10) (i : Fin 64) : ℤ :=
  match flagIndex i with
  | some j => factor t (action a j)
  | none => 0

theorem kernel_gram (i j : Fin 64) :
    kernel i j = ∑ a : Fin 24, ∑ t : Fin 10,
      (1 : ℤ) * fullFactor a t i * fullFactor a t j := by
  cases hi : flagIndex i <;> cases hj : flagIndex j <;>
    simp only [kernel, fullFactor, hi, hj, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [matrix_correct]
  simp only [gram_correct, Finset.mul_sum, mul_assoc]

end SingleSpectrum.C5Certificate.Block6
