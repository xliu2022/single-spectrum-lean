/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawEncoding
public import Mathlib.Data.Fintype.Perm
public import SingleSpectrum.Certificate.C5.Block0
public import SingleSpectrum.Certificate.C5.Block1
public import SingleSpectrum.Certificate.C5.Block2
public import SingleSpectrum.Certificate.C5.Block3
public import SingleSpectrum.Certificate.C5.Block4
public import SingleSpectrum.Certificate.C5.Block5
public import SingleSpectrum.Certificate.C5.Block6

/-! # Pure integer computation of the symmetrized six-vertex certificate -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open scoped BigOperators

local instance rawScorePermFintype : Fintype (Equiv.Perm (Fin 6)) := fintypePerm

def selectBits {k : ℕ} (b : BitVec 20) (indices : Fin k → Fin 20) : Fin (2 ^ k) :=
  (bitsOfFn (fun i => b.getLsbD (indices i))).toFin

def rootFourIndices : Fin 4 → Fin 20 := ![0, 1, 4, 10]
def rightFourIndices : Fin 4 → Fin 20 := ![2, 3, 9, 15]
def leftExtensionIndices : Fin 6 → Fin 20 := ![2, 5, 7, 11, 13, 16]
def rightExtensionIndices : Fin 6 → Fin 20 := ![3, 6, 8, 12, 14, 17]

def edgeBit (b : BitVec 20) (i : Fin 20) : Fin 2 :=
  if b.getLsbD i then 1 else 0

def fourRootKernel (root : Fin 16) (i j : Fin 64) : ℤ :=
  match root.val with
  | 0 => Block2.kernel i j
  | 1 => Block3.kernel i j
  | 3 => Block4.kernel i j
  | 7 => Block5.kernel i j
  | 15 => Block6.kernel i j
  | _ => 0

def localScore (b : BitVec 20) : ℤ :=
  Block0.kernel (edgeBit b 0) (edgeBit b 19) +
  Block1.kernel (selectBits b rootFourIndices) (selectBits b rightFourIndices) +
  fourRootKernel (selectBits b rootFourIndices)
    (selectBits b leftExtensionIndices) (selectBits b rightExtensionIndices)

def codeScore (b : BitVec 20) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 6), localScore (pullSix b σ)

def edgeCount (b : BitVec 20) : ℕ :=
  ∑ i : Fin 20, if b.getLsbD i then 1 else 0

def totalScore (b : BitVec 20) : ℤ :=
  216000000 * (edgeCount b : ℤ) + codeScore b

/-- The integer form of the desired `479/1000` bound. -/
def CertifiedBound (b : BitVec 20) : Prop := totalScore b ≤ 2069280000

instance (b : BitVec 20) : Decidable (CertifiedBound b) :=
  inferInstanceAs (Decidable (totalScore b ≤ 2069280000))


end SingleSpectrum.C5Certificate
