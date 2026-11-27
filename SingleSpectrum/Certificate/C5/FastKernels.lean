/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawScore

/-! # Equivalent fast access to the certified flag kernels

The original kernels retain their semantic definitions. These lookup
specializations are proved equal to them before use in finite arithmetic.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

def fastFlagIndex0 (i : Fin 2) : Option (Fin 2) := some i

theorem fastFlagIndex0_correct : ∀ i : Fin 2,
    Block0.flagIndex i = fastFlagIndex0 i := by decide +kernel

def fastKernel0 (i j : Fin 2) : ℤ := Block0.matrix i j

theorem fastKernel0_eq (i j : Fin 2) :
    fastKernel0 i j = Block0.kernel i j := by
  simp only [fastKernel0, Block0.kernel, fastFlagIndex0_correct, fastFlagIndex0]

private def fastFlagIndex1Data : LookupTree (Option (Fin 12)) :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (some 0)) (.leaf (some 1))) (.node 3 (.leaf (some 1)) (.leaf (some 2)))) (.node 6 (.node 5 (.leaf (some 3)) (.leaf (some 4))) (.node 7 (.leaf (some 4)) (.leaf (some 5))))) (.node 12 (.node 10 (.node 9 (.leaf (some 6)) (.leaf (some 7))) (.node 11 (.leaf (some 7)) (.leaf (some 8)))) (.node 14 (.node 13 (.leaf (some 9)) (.leaf (some 10))) (.node 15 (.leaf (some 10)) (.leaf (some 11))))))

def fastFlagIndex1 (i : Fin 16) : Option (Fin 12) :=
  fastFlagIndex1Data.get i.val

theorem fastFlagIndex1_correct : ∀ i : Fin 16,
    Block1.flagIndex i = fastFlagIndex1 i := by decide +kernel

def fastKernel1 (i j : Fin 16) : ℤ :=
  match fastFlagIndex1 i, fastFlagIndex1 j with
  | some a, some b => Block1.matrix a b
  | _, _ => 0

theorem fastKernel1_eq (i j : Fin 16) :
    fastKernel1 i j = Block1.kernel i j := by
  simp only [fastKernel1, Block1.kernel, fastFlagIndex1_correct]
  rfl

def fastFlagIndex2 (i : Fin 64) : Option (Fin 64) := some i

theorem fastFlagIndex2_correct : ∀ i : Fin 64,
    Block2.flagIndex i = fastFlagIndex2 i := by decide +kernel

def fastKernel2 (i j : Fin 64) : ℤ := Block2.matrix i j

theorem fastKernel2_eq (i j : Fin 64) :
    fastKernel2 i j = Block2.kernel i j := by
  simp only [fastKernel2, Block2.kernel, fastFlagIndex2_correct, fastFlagIndex2]

def fastFlagIndex3 (i : Fin 64) : Option (Fin 64) := some i

theorem fastFlagIndex3_correct : ∀ i : Fin 64,
    Block3.flagIndex i = fastFlagIndex3 i := by decide +kernel

def fastKernel3 (i j : Fin 64) : ℤ := Block3.matrix i j

theorem fastKernel3_eq (i j : Fin 64) :
    fastKernel3 i j = Block3.kernel i j := by
  simp only [fastKernel3, Block3.kernel, fastFlagIndex3_correct, fastFlagIndex3]

private def fastFlagIndex4Data : LookupTree (Option (Fin 50)) :=
  (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (some 0)) (.leaf (some 1))) (.node 3 (.leaf (some 2)) (.leaf (some 3)))) (.node 6 (.node 5 (.leaf (some 4)) (.leaf (some 5))) (.node 7 (.leaf (some 6)) (.leaf (some 7))))) (.node 12 (.node 10 (.node 9 (.leaf (some 8)) (.leaf (some 9))) (.node 11 (.leaf (some 10)) (.leaf (some 11)))) (.node 14 (.node 13 (.leaf (some 12)) (.leaf (some 13))) (.node 15 (.leaf (some 14)) (.leaf (some 15)))))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf (some 16)) (.leaf (some 17))) (.node 19 (.leaf (some 18)) (.leaf (some 19)))) (.node 22 (.node 21 (.leaf (some 20)) (.leaf (some 21))) (.node 23 (.leaf (some 22)) (.leaf (some 23))))) (.node 28 (.node 26 (.node 25 (.leaf (some 24)) (.leaf (some 25))) (.node 27 (.leaf (some 26)) (.leaf (some 27)))) (.node 30 (.node 29 (.leaf (some 28)) (.leaf (some 29))) (.node 31 (.leaf (some 30)) (.leaf (some 31))))))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf (some 32)) (.leaf (some 33))) (.node 35 (.leaf (some 34)) (.leaf (some 35)))) (.node 38 (.node 37 (.leaf (some 36)) (.leaf (some 37))) (.node 39 (.leaf (some 38)) (.leaf (some 39))))) (.node 44 (.node 42 (.node 41 (.leaf (some 40)) (.leaf (some 41))) (.node 43 (.leaf (some 42)) (.leaf (some 43)))) (.node 46 (.node 45 (.leaf none) (.leaf none)) (.node 47 (.leaf none) (.leaf none))))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf (some 44)) (.leaf (some 45))) (.node 51 (.leaf none) (.leaf none))) (.node 54 (.node 53 (.leaf (some 46)) (.leaf (some 47))) (.node 55 (.leaf none) (.leaf none)))) (.node 60 (.node 58 (.node 57 (.leaf (some 48)) (.leaf (some 49))) (.node 59 (.leaf none) (.leaf none))) (.node 62 (.node 61 (.leaf none) (.leaf none)) (.node 63 (.leaf none) (.leaf none)))))))

def fastFlagIndex4 (i : Fin 64) : Option (Fin 50) :=
  fastFlagIndex4Data.get i.val

theorem fastFlagIndex4_correct : ∀ i : Fin 64,
    Block4.flagIndex i = fastFlagIndex4 i := by decide +kernel

def fastKernel4 (i j : Fin 64) : ℤ :=
  match fastFlagIndex4 i, fastFlagIndex4 j with
  | some a, some b => Block4.matrix a b
  | _, _ => 0

theorem fastKernel4_eq (i j : Fin 64) :
    fastKernel4 i j = Block4.kernel i j := by
  simp only [fastKernel4, Block4.kernel, fastFlagIndex4_correct]
  rfl

private def fastFlagIndex5Data : LookupTree (Option (Fin 39)) :=
  (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (some 0)) (.leaf (some 1))) (.node 3 (.leaf (some 2)) (.leaf (some 3)))) (.node 6 (.node 5 (.leaf (some 4)) (.leaf (some 5))) (.node 7 (.leaf (some 6)) (.leaf (some 7))))) (.node 12 (.node 10 (.node 9 (.leaf (some 8)) (.leaf (some 9))) (.node 11 (.leaf (some 10)) (.leaf (some 11)))) (.node 14 (.node 13 (.leaf (some 12)) (.leaf (some 13))) (.node 15 (.leaf (some 14)) (.leaf (some 15)))))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf (some 16)) (.leaf (some 17))) (.node 19 (.leaf (some 18)) (.leaf (some 19)))) (.node 22 (.node 21 (.leaf (some 20)) (.leaf (some 21))) (.node 23 (.leaf (some 22)) (.leaf (some 23))))) (.node 28 (.node 26 (.node 25 (.leaf (some 24)) (.leaf (some 25))) (.node 27 (.leaf none) (.leaf none))) (.node 30 (.node 29 (.leaf none) (.leaf none)) (.node 31 (.leaf none) (.leaf none)))))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf (some 26)) (.leaf (some 27))) (.node 35 (.leaf (some 28)) (.leaf (some 29)))) (.node 38 (.node 37 (.leaf (some 30)) (.leaf (some 31))) (.node 39 (.leaf (some 32)) (.leaf (some 33))))) (.node 44 (.node 42 (.node 41 (.leaf (some 34)) (.leaf none)) (.node 43 (.leaf (some 35)) (.leaf none))) (.node 46 (.node 45 (.leaf none) (.leaf none)) (.node 47 (.leaf none) (.leaf none))))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf (some 36)) (.leaf none)) (.node 51 (.leaf none) (.leaf none))) (.node 54 (.node 53 (.leaf (some 37)) (.leaf none)) (.node 55 (.leaf none) (.leaf none)))) (.node 60 (.node 58 (.node 57 (.leaf (some 38)) (.leaf none)) (.node 59 (.leaf none) (.leaf none))) (.node 62 (.node 61 (.leaf none) (.leaf none)) (.node 63 (.leaf none) (.leaf none)))))))

def fastFlagIndex5 (i : Fin 64) : Option (Fin 39) :=
  fastFlagIndex5Data.get i.val

theorem fastFlagIndex5_correct : ∀ i : Fin 64,
    Block5.flagIndex i = fastFlagIndex5 i := by decide +kernel

def fastKernel5 (i j : Fin 64) : ℤ :=
  match fastFlagIndex5 i, fastFlagIndex5 j with
  | some a, some b => Block5.matrix a b
  | _, _ => 0

theorem fastKernel5_eq (i j : Fin 64) :
    fastKernel5 i j = Block5.kernel i j := by
  simp only [fastKernel5, Block5.kernel, fastFlagIndex5_correct]
  rfl

private def fastFlagIndex6Data : LookupTree (Option (Fin 30)) :=
  (.node 32 (.node 16 (.node 8 (.node 4 (.node 2 (.node 1 (.leaf (some 0)) (.leaf (some 1))) (.node 3 (.leaf (some 2)) (.leaf (some 3)))) (.node 6 (.node 5 (.leaf (some 4)) (.leaf (some 5))) (.node 7 (.leaf (some 6)) (.leaf (some 7))))) (.node 12 (.node 10 (.node 9 (.leaf (some 8)) (.leaf (some 9))) (.node 11 (.leaf (some 10)) (.leaf (some 11)))) (.node 14 (.node 13 (.leaf (some 12)) (.leaf none)) (.node 15 (.leaf none) (.leaf none))))) (.node 24 (.node 20 (.node 18 (.node 17 (.leaf (some 13)) (.leaf (some 14))) (.node 19 (.leaf (some 15)) (.leaf none))) (.node 22 (.node 21 (.leaf (some 16)) (.leaf (some 17))) (.node 23 (.leaf none) (.leaf none)))) (.node 28 (.node 26 (.node 25 (.leaf (some 18)) (.leaf (some 19))) (.node 27 (.leaf none) (.leaf none))) (.node 30 (.node 29 (.leaf none) (.leaf none)) (.node 31 (.leaf none) (.leaf none)))))) (.node 48 (.node 40 (.node 36 (.node 34 (.node 33 (.leaf (some 20)) (.leaf (some 21))) (.node 35 (.leaf (some 22)) (.leaf none))) (.node 38 (.node 37 (.leaf (some 23)) (.leaf none)) (.node 39 (.leaf (some 24)) (.leaf none)))) (.node 44 (.node 42 (.node 41 (.leaf (some 25)) (.leaf none)) (.node 43 (.leaf (some 26)) (.leaf none))) (.node 46 (.node 45 (.leaf none) (.leaf none)) (.node 47 (.leaf none) (.leaf none))))) (.node 56 (.node 52 (.node 50 (.node 49 (.leaf (some 27)) (.leaf none)) (.node 51 (.leaf none) (.leaf none))) (.node 54 (.node 53 (.leaf (some 28)) (.leaf none)) (.node 55 (.leaf none) (.leaf none)))) (.node 60 (.node 58 (.node 57 (.leaf (some 29)) (.leaf none)) (.node 59 (.leaf none) (.leaf none))) (.node 62 (.node 61 (.leaf none) (.leaf none)) (.node 63 (.leaf none) (.leaf none)))))))

def fastFlagIndex6 (i : Fin 64) : Option (Fin 30) :=
  fastFlagIndex6Data.get i.val

theorem fastFlagIndex6_correct : ∀ i : Fin 64,
    Block6.flagIndex i = fastFlagIndex6 i := by decide +kernel

def fastKernel6 (i j : Fin 64) : ℤ :=
  match fastFlagIndex6 i, fastFlagIndex6 j with
  | some a, some b => Block6.matrix a b
  | _, _ => 0

theorem fastKernel6_eq (i j : Fin 64) :
    fastKernel6 i j = Block6.kernel i j := by
  simp only [fastKernel6, Block6.kernel, fastFlagIndex6_correct]
  rfl

def fastFourRootKernel (root : Fin 16) (i j : Fin 64) : ℤ :=
  match root.val with
  | 0 => fastKernel2 i j
  | 1 => fastKernel3 i j
  | 3 => fastKernel4 i j
  | 7 => fastKernel5 i j
  | 15 => fastKernel6 i j
  | _ => 0

theorem fastFourRootKernel_eq (root : Fin 16) (i j : Fin 64) :
    fastFourRootKernel root i j = fourRootKernel root i j := by
  fin_cases root <;>
    simp only [fastFourRootKernel, fourRootKernel, fastKernel2_eq, fastKernel3_eq,
      fastKernel4_eq, fastKernel5_eq, fastKernel6_eq]

end SingleSpectrum.C5Certificate
