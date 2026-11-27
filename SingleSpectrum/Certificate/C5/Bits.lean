/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.SmallConfigurations
public import SingleSpectrum.Certificate.C5.RawBits

/-! # Bit-vector representations used by the finite C5 certificate

All conversions below are proved inverses. The numerical search does not
participate in the trust boundary: subsequent certificate checks are integer
equalities and inequalities checked by the Lean kernel.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate

structure TripleEncoding (n m : ℕ) where
  edge : Fin m → Finset (Fin n)
  uniform : ∀ i, (edge i).card = 3
  injective : Function.Injective edge
  complete : ∀ e : Finset (Fin n), e.card = 3 → ∃ i, edge i = e

namespace TripleEncoding

open RGraph

variable {n m : ℕ} (E : TripleEncoding n m)

def encode (H : RGraph 3 (Fin n)) : BitVec m :=
  bitsOfFn (fun i => decide (E.edge i ∈ H.edges))

def decode (b : BitVec m) : RGraph 3 (Fin n) where
  edges := (Finset.univ.filter (fun i : Fin m => b.getLsbD i = true)).image E.edge
  uniform := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact E.uniform i

@[simp] theorem bit_encode (H : RGraph 3 (Fin n)) (i : Fin m) :
    (E.encode H).getLsbD i = decide (E.edge i ∈ H.edges) :=
  getLsbD_bitsOfFn _ i

@[simp] theorem edge_mem_decode (b : BitVec m) (i : Fin m) :
    E.edge i ∈ (E.decode b).edges ↔ b.getLsbD i = true := by
  simp only [decode, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨j, hj, hji⟩
    exact E.injective hji ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

@[simp] theorem decode_encode (H : RGraph 3 (Fin n)) :
    E.decode (E.encode H) = H := by
  apply RGraph.ext
  ext e
  by_cases he : e.card = 3
  · obtain ⟨i, rfl⟩ := E.complete e he
    rw [E.edge_mem_decode, E.bit_encode, decide_eq_true_eq]
  · constructor
    · intro h
      exact (he ((E.decode (E.encode H)).uniform e h)).elim
    · intro h
      exact (he (H.uniform e h)).elim

@[simp] theorem encode_decode (b : BitVec m) :
    E.encode (E.decode b) = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h := E.bit_encode (E.decode b) ⟨i, hi⟩
  simpa only [edge_mem_decode, Bool.decide_eq_true] using h

theorem encode_injective : Function.Injective E.encode := by
  intro H K h
  simpa only [decode_encode] using congrArg E.decode h

end TripleEncoding

end SingleSpectrum.C5Certificate
