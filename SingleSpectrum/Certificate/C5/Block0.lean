/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Block0Data
public import SingleSpectrum.Certificate.C5.IntegerTables
public import Mathlib.Tactic.FinCases

/-! # Exact integer Gram certificate, block 0

The balanced integer lookup tables are elaborated in the separate data
module. All identities below are checked by the kernel on their entries.
Each row is verified separately to bound reduction memory.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block0
open scoped BigOperators

theorem gram_correct : ∀ i j : Fin 2,
    gram i j = ∑ t : Fin 1, factor t i * factor t j := by decide +kernel

theorem matrix_correct : ∀ i j : Fin 2,
    matrix i j = 24 * ∑ a : Fin 1, gram (action a i) (action a j) := by decide +kernel

def flagIndex : Fin 2 → Option (Fin 2) :=
  ![some 0, some 1]

def kernel (i j : Fin 2) : ℤ :=
  match flagIndex i, flagIndex j with
  | some a, some b => matrix a b
  | _, _ => 0

def fullFactor (a : Fin 1) (t : Fin 1) (i : Fin 2) : ℤ :=
  match flagIndex i with
  | some j => factor t (action a j)
  | none => 0

theorem kernel_gram (i j : Fin 2) :
    kernel i j = ∑ a : Fin 1, ∑ t : Fin 1,
      (24 : ℤ) * fullFactor a t i * fullFactor a t j := by
  cases hi : flagIndex i <;> cases hj : flagIndex j <;>
    simp only [kernel, fullFactor, hi, hj, mul_zero, zero_mul, Finset.sum_const_zero]
  rw [matrix_correct]
  simp only [gram_correct, Finset.mul_sum, mul_assoc]

end SingleSpectrum.C5Certificate.Block0
