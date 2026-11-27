/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawScore
public import Mathlib.Data.Fintype.Pi

/-! # Arithmetic packing for the four-bit and six-bit score indices

The finite function spaces have respectively 16 and 64 elements. The two
closed checks identify explicit arithmetic packing with the original
little-endian `bitsOfFn` construction. The selection lemmas then hold for
every graph bitvector and every choice of indices.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

def packBits4 (f : Fin 4 → Bool) : Fin 16 :=
  (BitVec.ofNat 4
    ((f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat + 8 * (f 3).toNat)).toFin

def packBits6 (f : Fin 6 → Bool) : Fin 64 :=
  (BitVec.ofNat 6
    ((f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat +
      8 * (f 3).toNat + 16 * (f 4).toNat + 32 * (f 5).toNat)).toFin

theorem packBits4_eq_bitsOfFn : ∀ f : Fin 4 → Bool,
    packBits4 f = (bitsOfFn f).toFin := by
  decide +kernel

theorem packBits6_eq_bitsOfFn : ∀ f : Fin 6 → Bool,
    packBits6 f = (bitsOfFn f).toFin := by
  decide +kernel

def fastSelect4 (b : BitVec 20) (indices : Fin 4 → Fin 20) : Fin 16 :=
  packBits4 (fun i => b.getLsbD (indices i))

def fastSelect6 (b : BitVec 20) (indices : Fin 6 → Fin 20) : Fin 64 :=
  packBits6 (fun i => b.getLsbD (indices i))

theorem fastSelect4_eq (b : BitVec 20) (indices : Fin 4 → Fin 20) :
    fastSelect4 b indices = selectBits b indices :=
  packBits4_eq_bitsOfFn (fun i => b.getLsbD (indices i))

theorem fastSelect6_eq (b : BitVec 20) (indices : Fin 6 → Fin 20) :
    fastSelect6 b indices = selectBits b indices :=
  packBits6_eq_bitsOfFn (fun i => b.getLsbD (indices i))

end SingleSpectrum.C5Certificate
