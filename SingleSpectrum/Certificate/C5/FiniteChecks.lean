/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Representatives
public import SingleSpectrum.Certificate.C5.ReductionData0
public import SingleSpectrum.Certificate.C5.ReductionData1
public import SingleSpectrum.Certificate.C5.ReductionData2
public import SingleSpectrum.Certificate.C5.ReductionData3
public import SingleSpectrum.Certificate.C5.ReductionData4
public import SingleSpectrum.Certificate.C5.ReductionData5
public import SingleSpectrum.Certificate.C5.ReductionData6
public import SingleSpectrum.Certificate.C5.ReductionData7
public import SingleSpectrum.Certificate.C5.ReductionData8
public import SingleSpectrum.Certificate.C5.ReductionData9
public import SingleSpectrum.Certificate.C5.ReductionData10
public import SingleSpectrum.Certificate.C5.ReductionData11
public import SingleSpectrum.Certificate.C5.ReductionData12
public import SingleSpectrum.Certificate.C5.ReductionData13
public import SingleSpectrum.Certificate.C5.ReductionData14
public import SingleSpectrum.Certificate.C5.ReductionData15
public import SingleSpectrum.Certificate.C5.ReductionData16
public import SingleSpectrum.Certificate.C5.ReductionData17
public import SingleSpectrum.Certificate.C5.ReductionData18
public import SingleSpectrum.Certificate.C5.ReductionData19
public import SingleSpectrum.Certificate.C5.ReductionData20
public import SingleSpectrum.Certificate.C5.ReductionData21
public import SingleSpectrum.Certificate.C5.ReductionData22
public import SingleSpectrum.Certificate.C5.ReductionData23
public import SingleSpectrum.Certificate.C5.ReductionData24
public import SingleSpectrum.Certificate.C5.ReductionData25
public import SingleSpectrum.Certificate.C5.ReductionData26
public import SingleSpectrum.Certificate.C5.ReductionData27
public import SingleSpectrum.Certificate.C5.ReductionData28
public import SingleSpectrum.Certificate.C5.ReductionData29
public import SingleSpectrum.Certificate.C5.ReductionData30
public import SingleSpectrum.Certificate.C5.ReductionData31
public import SingleSpectrum.Certificate.C5.ReductionData32
public import SingleSpectrum.Certificate.C5.ReductionData33

/-! # The finite verification obligations for the C5 certificate

A reduction record either gives a contained tight-five-cycle or an explicit
permutation to one of the 835 representatives. No classification theorem
is assumed from the untrusted generator.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate

def reductionTable : Fin 34 → ℕ :=
  ![reductionData0, reductionData1, reductionData2, reductionData3, reductionData4, reductionData5, reductionData6, reductionData7, reductionData8, reductionData9, reductionData10, reductionData11, reductionData12, reductionData13, reductionData14, reductionData15, reductionData16, reductionData17, reductionData18, reductionData19, reductionData20, reductionData21, reductionData22, reductionData23, reductionData24, reductionData25, reductionData26, reductionData27, reductionData28, reductionData29, reductionData30, reductionData31, reductionData32, reductionData33]

def reductionRecord (i : Fin 34) (j : Fin 1024) : ℕ :=
  reductionTable i / 1048576 ^ j.val % 1048576

def recordCycle (v : ℕ) : Fin 72 := ⟨v % 72, Nat.mod_lt _ (by decide +kernel)⟩
def recordPermutation (v : ℕ) : Fin 720 := ⟨v % 720, Nat.mod_lt _ (by decide +kernel)⟩
def recordRepresentative (v : ℕ) : Fin 835 :=
  ⟨(v / 720 - 1) % 835, Nat.mod_lt _ (by decide +kernel)⟩

def ReductionValid (b : BitVec 20) (v : ℕ) : Prop :=
  if v < 720 then
    b &&& cycleMask (recordCycle v) = cycleMask (recordCycle v)
  else
    pullSix b (sixPermutation (recordPermutation v)) = representative (recordRepresentative v)

instance (b : BitVec 20) (v : ℕ) : Decidable (ReductionValid b v) := by
  unfold ReductionValid
  infer_instance

def RootReductionsValid : Prop :=
  ∀ i : Fin 1024,
    rootFive (pullSix (joinSix (BitVec.ofFin i) 0)
      (rootPermutation (rootReductionPermutation i))) =
        rootRepresentative (rootReductionRepresentative i)

def ExtensionReductionsValid : Prop :=
  ∀ i : Fin 34, ∀ j : Fin 1024,
    ReductionValid (joinSix (rootRepresentative i) (BitVec.ofFin j)) (reductionRecord i j)

end SingleSpectrum.C5Certificate
