/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
import SingleSpectrum.Certificate.C5.Representatives
import SingleSpectrum.Certificate.C5.ReductionData0
import SingleSpectrum.Certificate.C5.ReductionData1
import SingleSpectrum.Certificate.C5.ReductionData2
import SingleSpectrum.Certificate.C5.ReductionData3
import SingleSpectrum.Certificate.C5.ReductionData4
import SingleSpectrum.Certificate.C5.ReductionData5
import SingleSpectrum.Certificate.C5.ReductionData6
import SingleSpectrum.Certificate.C5.ReductionData7
import SingleSpectrum.Certificate.C5.ReductionData8
import SingleSpectrum.Certificate.C5.ReductionData9
import SingleSpectrum.Certificate.C5.ReductionData10
import SingleSpectrum.Certificate.C5.ReductionData11
import SingleSpectrum.Certificate.C5.ReductionData12
import SingleSpectrum.Certificate.C5.ReductionData13
import SingleSpectrum.Certificate.C5.ReductionData14
import SingleSpectrum.Certificate.C5.ReductionData15
import SingleSpectrum.Certificate.C5.ReductionData16
import SingleSpectrum.Certificate.C5.ReductionData17
import SingleSpectrum.Certificate.C5.ReductionData18
import SingleSpectrum.Certificate.C5.ReductionData19
import SingleSpectrum.Certificate.C5.ReductionData20
import SingleSpectrum.Certificate.C5.ReductionData21
import SingleSpectrum.Certificate.C5.ReductionData22
import SingleSpectrum.Certificate.C5.ReductionData23
import SingleSpectrum.Certificate.C5.ReductionData24
import SingleSpectrum.Certificate.C5.ReductionData25
import SingleSpectrum.Certificate.C5.ReductionData26
import SingleSpectrum.Certificate.C5.ReductionData27
import SingleSpectrum.Certificate.C5.ReductionData28
import SingleSpectrum.Certificate.C5.ReductionData29
import SingleSpectrum.Certificate.C5.ReductionData30
import SingleSpectrum.Certificate.C5.ReductionData31
import SingleSpectrum.Certificate.C5.ReductionData32
import SingleSpectrum.Certificate.C5.ReductionData33

/-! # The finite verification obligations for the C5 certificate

A reduction record either gives a contained tight-five-cycle or an explicit
permutation to one of the 835 representatives. No classification theorem
is assumed from the untrusted generator.
-/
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
