/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Bits
public import SingleSpectrum.Certificate.C5.RawEncoding

/-! # Soundness of the finite hypergraph encodings -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph
open scoped BigOperators

abbrev encodingFive : TripleEncoding 5 10 where
  edge := triplesFive
  uniform := by decide +kernel
  injective := by decide +kernel
  complete := by decide +kernel

abbrev encodingSix : TripleEncoding 6 20 where
  edge := triplesSix
  uniform := by decide +kernel
  injective := by decide +kernel
  complete := by decide +kernel

abbrev encodeFive := encodingFive.encode
abbrev decodeFive := encodingFive.decode
abbrev encodeSix := encodingSix.encode
abbrev decodeSix := encodingSix.decode

theorem triplesSix_index {e : Finset (Fin 6)} (he : e.card = 3) :
    triplesSix (indexSix e) = e := by
  obtain ⟨i, rfl⟩ := encodingSix.complete e he
  change triplesSix (indexSix (triplesSix i)) = triplesSix i
  rw [indexSix_triples]

theorem decode_pullSix (b : BitVec 20) (p : Fin 6 → Fin 6)
    (hp : Function.Injective p) :
    decodeSix (pullSix b p) = (decodeSix b).samplePullback p := by
  apply RGraph.ext
  ext e
  by_cases he : e.card = 3
  · obtain ⟨i, rfl⟩ := encodingSix.complete e he
    have hcard : ((triplesSix i).image p).card = 3 := by
      rw [Finset.card_image_of_injective _ hp]
      exact encodingSix.uniform i
    rw [encodingSix.edge_mem_decode]
    simp only [pullSix, getLsbD_bitsOfFn, mem_samplePullback, encodingSix.uniform,
      true_and]
    change b.getLsbD (indexSix ((triplesSix i).image p)) = true ↔
      (triplesSix i).image p ∈ (decodeSix b).edges
    have hm := encodingSix.edge_mem_decode b (indexSix ((triplesSix i).image p))
    change triplesSix (indexSix ((triplesSix i).image p)) ∈ (decodeSix b).edges ↔
      b.getLsbD (indexSix ((triplesSix i).image p)) = true at hm
    rw [triplesSix_index hcard] at hm
    exact hm.symm
  · constructor
    · intro h
      exact (he ((decodeSix (pullSix b p)).uniform e h)).elim
    · intro h
      exact (he (mem_samplePullback.mp h).1).elim

theorem pullSix_encode (H : RGraph 3 (Fin 6)) (p : Fin 6 → Fin 6)
    (hp : Function.Injective p) :
    pullSix (encodeSix H) p = encodeSix (H.samplePullback p) := by
  have h := decode_pullSix (encodeSix H) p hp
  have h' := congrArg encodeSix h
  simpa only [TripleEncoding.encode_decode, TripleEncoding.decode_encode] using h'

theorem decode_rootFive (b : BitVec 20) :
    decodeFive (rootFive b) = (decodeSix b).samplePullback Fin.castSucc := by
  apply RGraph.ext
  ext e
  by_cases he : e.card = 3
  · obtain ⟨i, rfl⟩ := encodingFive.complete e he
    rw [encodingFive.edge_mem_decode]
    simp only [rootFive, getLsbD_bitsOfFn, mem_samplePullback,
      encodingFive.uniform, true_and]
    change b.getLsbD (rootFiveIndices i) = true ↔
      (triplesFive i).image Fin.castSucc ∈ (decodeSix b).edges
    rw [← triplesSix_rootFive]
    exact (encodingSix.edge_mem_decode _ _).symm
  · constructor
    · intro h
      exact (he ((decodeFive (rootFive b)).uniform e h)).elim
    · intro h
      exact (he (mem_samplePullback.mp h).1).elim


end SingleSpectrum.C5Certificate
