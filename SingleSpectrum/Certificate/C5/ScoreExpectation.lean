/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.FlagSampling
public import SingleSpectrum.Certificate.C5.Score
public import SingleSpectrum.Certificate.C5.GramData

/-! # Nonnegative expectation of the exact C5 certificate score

The three terms in the local score have respectively zero, two and four
roots. Their extensions are independent pairs of triples, pairs and single
vertices. Every bit-index identification is checked on the explicit finite
coordinate maps, while the expectation calculation is the general finite
positive-kernel theorem.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph
open scoped BigOperators

local instance scoreExpectationPermFintype : Fintype (Equiv.Perm (Fin 6)) := fintypePerm

/-- Read a list of potential triples as a finite flag index. -/
def readFlag {n k : ℕ} (edges : Fin k → Finset (Fin n))
    (H : RGraph 3 (Fin n)) : Fin (2 ^ k) :=
  (bitsOfFn (fun i => decide (edges i ∈ H.edges))).toFin

def fourTriples : Fin 4 → Finset (Fin 4) :=
  ![{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}]

def extensionTriples : Fin 6 → Finset (Fin 5) :=
  ![{0,1,4}, {0,2,4}, {0,3,4}, {1,2,4}, {1,3,4}, {2,3,4}]

def tripleFlag (H : RGraph 3 (Fin 3)) : Fin 2 :=
  if ({0,1,2} : Finset (Fin 3)) ∈ H.edges then 1 else 0

abbrev fourVertexFlag : RGraph 3 (Fin 4) → Fin 16 := readFlag fourTriples
abbrev oneVertexExtensionFlag : RGraph 3 (Fin 5) → Fin 64 := readFlag extensionTriples

private theorem selectBits_encode_eq_readFlag {n k : ℕ} (H : RGraph 3 (Fin 6))
    (edges : Fin k → Finset (Fin n)) (hu : ∀ i, (edges i).card = 3)
    (p : Fin n → Fin 6) (indices : Fin k → Fin 20)
    (hi : ∀ i, triplesSix (indices i) = (edges i).image p) :
    selectBits (encodeSix H) indices = readFlag edges (H.samplePullback p) := by
  unfold selectBits readFlag
  apply congrArg (fun b : BitVec k => b.toFin)
  apply congrArg bitsOfFn
  funext i
  rw [encodingSix.bit_encode]
  simp only [mem_samplePullback, hu, true_and, hi]

private theorem edgeBit_left_triple (H : RGraph 3 (Fin 6)) :
    edgeBit (encodeSix H) 0 = tripleFlag (H.samplePullback (flagLeftPositions 0 3)) := by
  have hc : ({0,1,2} : Finset (Fin 3)).card = 3 := by decide +kernel
  have he : ({0,1,2} : Finset (Fin 3)).image (flagLeftPositions 0 3) =
      triplesSix 0 := by decide +kernel
  simp only [edgeBit, tripleFlag, encodingSix.bit_encode, mem_samplePullback,
    hc, he, true_and, decide_eq_true_eq]

private theorem edgeBit_right_triple (H : RGraph 3 (Fin 6)) :
    edgeBit (encodeSix H) 19 = tripleFlag (H.samplePullback (flagRightPositions 0 3)) := by
  have hc : ({0,1,2} : Finset (Fin 3)).card = 3 := by decide +kernel
  have he : ({0,1,2} : Finset (Fin 3)).image (flagRightPositions 0 3) =
      triplesSix 19 := by decide +kernel
  simp only [edgeBit, tripleFlag, encodingSix.bit_encode, mem_samplePullback,
    hc, he, true_and, decide_eq_true_eq]

private theorem selectBits_left_four (H : RGraph 3 (Fin 6)) :
    selectBits (encodeSix H) rootFourIndices =
      fourVertexFlag (H.samplePullback (flagLeftPositions 2 2)) :=
  selectBits_encode_eq_readFlag H fourTriples (by decide +kernel)
    (flagLeftPositions 2 2) rootFourIndices (by decide +kernel)

private theorem selectBits_right_four (H : RGraph 3 (Fin 6)) :
    selectBits (encodeSix H) rightFourIndices =
      fourVertexFlag (H.samplePullback (flagRightPositions 2 2)) :=
  selectBits_encode_eq_readFlag H fourTriples (by decide +kernel)
    (flagRightPositions 2 2) rightFourIndices (by decide +kernel)

private theorem selectBits_root_four (H : RGraph 3 (Fin 6)) :
    selectBits (encodeSix H) rootFourIndices =
      fourVertexFlag (H.samplePullback (flagRootPositions 4 1)) :=
  selectBits_encode_eq_readFlag H fourTriples (by decide +kernel)
    (flagRootPositions 4 1) rootFourIndices (by decide +kernel)

private theorem selectBits_left_extension (H : RGraph 3 (Fin 6)) :
    selectBits (encodeSix H) leftExtensionIndices =
      oneVertexExtensionFlag (H.samplePullback (flagLeftPositions 4 1)) :=
  selectBits_encode_eq_readFlag H extensionTriples (by decide +kernel)
    (flagLeftPositions 4 1) leftExtensionIndices (by decide +kernel)

private theorem selectBits_right_extension (H : RGraph 3 (Fin 6)) :
    selectBits (encodeSix H) rightExtensionIndices =
      oneVertexExtensionFlag (H.samplePullback (flagRightPositions 4 1)) :=
  selectBits_encode_eq_readFlag H extensionTriples (by decide +kernel)
    (flagRightPositions 4 1) rightExtensionIndices (by decide +kernel)

theorem fourRootKernel_nonnegative (root : Fin 16) :
    QuadraticNonnegative (fun i j => (fourRootKernel root i j : ℝ)) := by
  fin_cases root
  · exact block2_nonnegative
  · exact block3_nonnegative
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · exact block4_nonnegative
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · exact block5_nonnegative
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · simpa only [fourRootKernel, Int.cast_zero] using
      (QuadraticNonnegative.zero (F := Fin 64))
  · exact block6_nonnegative

/-- The concrete bit score is precisely a sum of three rooted flag kernels. -/
theorem localScore_encode_eq_rootedFlagScores (H : RGraph 3 (Fin 6)) :
    (localScore (encodeSix H) : ℝ) =
      rootedFlagScore (m := 0) (n := 3)
        (fun _ i j => (Block0.kernel i j : ℝ)) tripleFlag H +
      rootedFlagScore (m := 2) (n := 2)
        (fun _ i j => (Block1.kernel i j : ℝ)) fourVertexFlag H +
      rootedFlagScore (m := 4) (n := 1)
        (fun R i j => (fourRootKernel (fourVertexFlag R) i j : ℝ))
        oneVertexExtensionFlag H := by
  unfold localScore
  simp only [Int.cast_add]
  rw [edgeBit_left_triple, edgeBit_right_triple,
    selectBits_right_four, selectBits_left_extension, selectBits_right_extension]
  rw [show (Block1.kernel (selectBits (encodeSix H) rootFourIndices)
      (fourVertexFlag (H.samplePullback (flagRightPositions 2 2))) : ℝ) =
      (Block1.kernel (fourVertexFlag (H.samplePullback (flagLeftPositions 2 2)))
        (fourVertexFlag (H.samplePullback (flagRightPositions 2 2))) : ℝ) by
    rw [selectBits_left_four]]
  rw [selectBits_root_four]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The local integer score has nonnegative expectation under every
independent weighted sample, even when sampled vertices repeat. -/
theorem expected_localScore_nonneg (G : RGraph 3 V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    0 ≤ ∑ f : Fin 6 → V, sampleWeight x f * (localScore (encodeSix (G.samplePullback f)) : ℝ) := by
  have h0 := G.sum_sampleWeight_rootedFlagScore_nonneg (m := 0) (n := 3) hx.1
    (fun _ i j => (Block0.kernel i j : ℝ)) tripleFlag (fun _ => block0_nonnegative)
  have h1 := G.sum_sampleWeight_rootedFlagScore_nonneg (m := 2) (n := 2) hx.1
    (fun _ i j => (Block1.kernel i j : ℝ)) fourVertexFlag (fun _ => block1_nonnegative)
  have h4 := G.sum_sampleWeight_rootedFlagScore_nonneg (m := 4) (n := 1) hx.1
    (fun R i j => (fourRootKernel (fourVertexFlag R) i j : ℝ))
    oneVertexExtensionFlag (fun R => fourRootKernel_nonnegative (fourVertexFlag R))
  simpa only [localScore_encode_eq_rootedFlagScores, mul_add, Finset.sum_add_distrib] using
    add_nonneg (add_nonneg h0 h1) h4

/-- Symmetrizing the concrete score over all 720 permutations preserves its
nonnegative expectation. -/
theorem expected_codeScore_nonneg (G : RGraph 3 V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    0 ≤ ∑ f : Fin 6 → V, sampleWeight x f * (codeScore (encodeSix (G.samplePullback f)) : ℝ) := by
  have h := G.sum_sampleWeight_symmetrized_score_nonneg x
    (fun H => (localScore (encodeSix H) : ℝ)) (expected_localScore_nonneg G hx)
  simpa only [codeScore_encode, Int.cast_sum] using h

end SingleSpectrum.C5Certificate
