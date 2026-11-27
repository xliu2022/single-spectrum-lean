/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.PermutationEdgeMaps
public import SingleSpectrum.Certificate.C5.RawScore
public import SingleSpectrum.Certificate.C5.FastKernels
public import SingleSpectrum.Certificate.C5.FastSelectBits

/-! # A proved computational specialization of the integer score -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open scoped BigOperators
local instance fastScorePermFintype : Fintype (Equiv.Perm (Fin 6)) := fintypePerm

def fastPullSix (b : BitVec 20) (p : Fin 20 → Fin 20) : BitVec 20 :=
  bitsOfFn (fun i => b.getLsbD (p i))

/-- Read the required bits through the permutation directly, without first
reconstructing all twenty bits of the relabelled graph. -/
def fastLocalScore (b : BitVec 20) (p : Fin 20 → Fin 20) : ℤ :=
  fastKernel0 (edgeBit b (p 0)) (edgeBit b (p 19)) +
  fastKernel1 (fastSelect4 b (p ∘ rootFourIndices))
    (fastSelect4 b (p ∘ rightFourIndices)) +
  fastFourRootKernel (fastSelect4 b (p ∘ rootFourIndices))
    (fastSelect6 b (p ∘ leftExtensionIndices))
    (fastSelect6 b (p ∘ rightExtensionIndices))

theorem localScore_fastPullSix (b : BitVec 20) (p : Fin 20 → Fin 20) :
    localScore (fastPullSix b p) = fastLocalScore b p := by
  simp only [localScore, fastLocalScore, fastSelect4_eq, fastSelect6_eq,
    edgeBit, selectBits, fastPullSix,
    getLsbD_bitsOfFn, Function.comp_apply, fastKernel0_eq, fastKernel1_eq,
    fastFourRootKernel_eq]

def fastCodeScore (b : BitVec 20) : ℤ :=
  (permutationEdgeMaps.map (fun p => fastLocalScore b p)).sum

theorem codeScore_eq_fast (b : BitVec 20) : codeScore b = fastCodeScore b := by
  unfold fastCodeScore
  simp only [← localScore_fastPullSix]
  rw [← permutationEdgeMaps_correct, List.map_map]
  rfl

end SingleSpectrum.C5Certificate
