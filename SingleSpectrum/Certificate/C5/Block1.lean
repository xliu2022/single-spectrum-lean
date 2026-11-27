/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Block1Data
public import SingleSpectrum.Certificate.C5.IntegerTables
public import Mathlib.Tactic.FinCases

/-! # Exact integer Gram certificate, block 1

The balanced integer lookup tables are elaborated in the separate data
module. All identities below are checked by the kernel on their entries.
Each row is verified separately to bound reduction memory.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block1
open scoped BigOperators

theorem gram_correct : ∀ i j : Fin 12,
    gram i j = ∑ t : Fin 6, factor t i * factor t j := by decide +kernel

theorem matrix_correct : ∀ i j : Fin 12,
    matrix i j = 12 * ∑ a : Fin 2, gram (action a i) (action a j) := by decide +kernel

def flagIndex : Fin 16 → Option (Fin 12) :=
  ![some 0, some 1, some 1, some 2, some 3, some 4, some 4, some 5, some 6, some 7, some 7, some 8, some 9, some 10, some 10, some 11]

def kernel (i j : Fin 16) : ℤ :=
  match flagIndex i, flagIndex j with
  | some a, some b => matrix a b
  | _, _ => 0

def fullFactor (a : Fin 2) (t : Fin 6) (i : Fin 16) : ℤ :=
  match flagIndex i with
  | some j => factor t (action a j)
  | none => 0

theorem kernel_gram (i j : Fin 16) :
    kernel i j = ∑ a : Fin 2, ∑ t : Fin 6,
      (12 : ℤ) * fullFactor a t i * fullFactor a t j := by
  cases hi : flagIndex i <;> cases hj : flagIndex j <;>
    simp only [kernel, fullFactor, hi, hj, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [matrix_correct]
  simp only [gram_correct, Finset.mul_sum, mul_assoc]

end SingleSpectrum.C5Certificate.Block1
