/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Data.List.GetD
public import Mathlib.Data.Fin.VecNotation
public import Init.Data.BitVec.Lemmas

/-! # Small computational bit-vector layer for kernel certificate checking -/

@[expose] public section

namespace SingleSpectrum.C5Certificate

def bitsOfFn {n : ℕ} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

@[simp] theorem getLsbD_bitsOfFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (bitsOfFn f).getLsbD i = f i := by
  simp only [bitsOfFn, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem bitsOfFn_getLsbD {n : ℕ} (b : BitVec n) :
    bitsOfFn (fun i : Fin n => b.getLsbD i) = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact getLsbD_bitsOfFn _ ⟨i, hi⟩


end SingleSpectrum.C5Certificate
