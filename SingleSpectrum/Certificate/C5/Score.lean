/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Encoding
public import SingleSpectrum.Certificate.C5.RawScore

/-! # Relating the integer score to actual hypergraphs -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph
open scoped BigOperators

local instance scorePermFintype : Fintype (Equiv.Perm (Fin 6)) := fintypePerm

theorem edgeCount_eq_card (b : BitVec 20) : edgeCount b = (decodeSix b).edges.card := by
  change _ = ((Finset.univ.filter (fun i : Fin 20 => b.getLsbD i = true)).image
    triplesSix).card
  rw [Finset.card_image_of_injective _ encodingSix.injective]
  simp only [edgeCount, Finset.card_filter]

theorem codeScore_encode (H : RGraph 3 (Fin 6)) :
    codeScore (encodeSix H) =
      ∑ σ : Equiv.Perm (Fin 6), localScore (encodeSix (H.samplePullback σ)) := by
  apply Finset.sum_congr rfl
  intro σ _
  rw [pullSix_encode H σ σ.injective]


end SingleSpectrum.C5Certificate
