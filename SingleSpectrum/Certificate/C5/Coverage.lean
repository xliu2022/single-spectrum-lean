/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.FiniteChecks
public import SingleSpectrum.Certificate.C5.CycleWitnesses
public import SingleSpectrum.Certificate.C5.Score
public import SingleSpectrum.Lagrangian.FlagSampling

/-! # Soundness of the finite case cover

The cover first relabels the graph on five positions to one of 34 types,
then checks every possible extension by the sixth position. A record
contains either a concrete forbidden-cycle map or a concrete isomorphism
to one of the 835 representatives. The bounds for those representatives
are separate finite verification obligations.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph
open scoped BigOperators

local instance coveragePermFintype : Fintype (Equiv.Perm (Fin 6)) := fintypePerm

theorem codeScore_pullSix (b : BitVec 20) (σ : Equiv.Perm (Fin 6)) :
    codeScore (pullSix b σ) = codeScore b := by
  have henc : encodeSix (decodeSix b) = b := encodingSix.encode_decode b
  calc
    codeScore (pullSix b σ) =
        codeScore (encodeSix ((decodeSix b).samplePullback σ)) := by
      rw [← pullSix_encode _ σ σ.injective, henc]
    _ = ∑ τ : Equiv.Perm (Fin 6),
        localScore (encodeSix (((decodeSix b).samplePullback σ).samplePullback τ)) :=
      codeScore_encode _
    _ = ∑ τ : Equiv.Perm (Fin 6),
        localScore (encodeSix ((decodeSix b).samplePullback τ)) :=
      sum_score_samplePullback_perm _ σ (fun H => localScore (encodeSix H))
    _ = codeScore b := by
      rw [← codeScore_encode, henc]

theorem totalScore_pullSix (b : BitVec 20) (σ : Equiv.Perm (Fin 6)) :
    totalScore (pullSix b σ) = totalScore b := by
  simp only [totalScore, edgeCount_eq_card, decode_pullSix b σ σ.injective,
    card_edges_samplePullback_perm, codeScore_pullSix]

theorem noHom_pullSix {b : BitVec 20}
    (h : ¬ Nonempty (Hom tightFiveCycle (decodeSix b))) (σ : Equiv.Perm (Fin 6)) :
    ¬ Nonempty (Hom tightFiveCycle (decodeSix (pullSix b σ))) := by
  rw [decode_pullSix b σ σ.injective]
  rintro ⟨f⟩
  exact h ⟨((decodeSix b).sampleHom σ).comp f⟩

theorem hom_of_cycleMask_subset {b : BitVec 20} (i : Fin 72)
    (h : b &&& cycleMask i = cycleMask i) :
    Nonempty (Hom tightFiveCycle (decodeSix b)) := by
  have hsub : (decodeSix (cycleMask i)).edges ⊆ (decodeSix b).edges := by
    intro e he
    obtain ⟨j, rfl⟩ := encodingSix.complete e ((decodeSix (cycleMask i)).uniform e he)
    have hc := (encodingSix.edge_mem_decode _ _).mp he
    apply (encodingSix.edge_mem_decode _ _).mpr
    have hb := congrArg (fun c : BitVec 20 => c.getLsbD j) h
    simpa only [BitVec.getLsbD_and, hc, Bool.and_true] using hb
  exact ⟨(inclusion hsub).comp (cycleHom i)⟩

theorem bound_of_reduction
    (hrep : ∀ i : Fin 835, CertifiedBound (representative i))
    {b : BitVec 20} {v : ℕ} (hv : ReductionValid b v)
    (hfree : ¬ Nonempty (Hom tightFiveCycle (decodeSix b))) : CertifiedBound b := by
  by_cases hsmall : v < 720
  · have hmask : b &&& cycleMask (recordCycle v) = cycleMask (recordCycle v) := by
      simpa only [ReductionValid, ite_eq_left hsmall] using hv
    exact (hfree (hom_of_cycleMask_subset _ hmask)).elim
  · have heq : pullSix b (sixPermutation (recordPermutation v)) =
        representative (recordRepresentative v) := by
      simpa only [ReductionValid, ite_eq_right hsmall] using hv
    have hb := hrep (recordRepresentative v)
    rw [← heq] at hb
    simpa only [CertifiedBound, totalScore_pullSix] using hb

theorem joinSix_bit_root (a b : BitVec 10) (j : Fin 10) :
    (joinSix a b).getLsbD (rootFiveIndices j) = a.getLsbD j := by
  have h := congrArg (fun c : BitVec 10 => c.getLsbD j) (rootFive_joinSix a b)
  simpa only [rootFive, getLsbD_bitsOfFn] using h

theorem rootFive_pullSix_joinSix (a b c : BitVec 10) (p : Fin 120) :
    rootFive (pullSix (joinSix a b) (rootPermutation p)) =
      rootFive (pullSix (joinSix a c) (rootPermutation p)) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h (j : Fin 10) :
      (rootFive (pullSix (joinSix a b) (rootPermutation p))).getLsbD j =
        (rootFive (pullSix (joinSix a c) (rootPermutation p))).getLsbD j := by
    simp only [rootFive, pullSix, getLsbD_bitsOfFn, root_edge_index, joinSix_bit_root]
  exact h ⟨i, hi⟩

theorem exists_root_normalization (hroot : RootReductionsValid) (b : BitVec 20) :
    ∃ σ : Equiv.Perm (Fin 6), ∃ i : Fin 34, ∃ j : Fin 1024,
      pullSix b σ = joinSix (rootRepresentative i) (BitVec.ofFin j) := by
  let a : Fin 1024 := (rootFive b).toFin
  let p := rootReductionPermutation a
  let σ := rootPermutation p
  let i := rootReductionRepresentative a
  have hfirst : rootFive (pullSix b σ) = rootRepresentative i := by
    calc
      rootFive (pullSix b σ) =
          rootFive (pullSix (joinSix (rootFive b) (starFive b)) σ) := by
        rw [joinSix_root_star]
      _ = rootFive (pullSix (joinSix (rootFive b) 0) σ) :=
        rootFive_pullSix_joinSix _ _ _ p
      _ = rootRepresentative i := hroot a
  refine ⟨σ, i, (starFive (pullSix b σ)).toFin, ?_⟩
  rw [BitVec.ofFin_toFin, ← hfirst, joinSix_root_star]

/-- Exhaustive coverage follows from the two explicit, finite tables. -/
theorem bound_of_finite_checks
    (hrep : ∀ i : Fin 835, CertifiedBound (representative i))
    (hroot : RootReductionsValid) (hext : ExtensionReductionsValid)
    (b : BitVec 20) (hfree : ¬ Nonempty (Hom tightFiveCycle (decodeSix b))) :
    CertifiedBound b := by
  obtain ⟨σ, i, j, heq⟩ := exists_root_normalization hroot b
  have hred := hext i j
  rw [← heq] at hred
  have hb := bound_of_reduction hrep hred (noHom_pullSix hfree σ)
  simpa only [CertifiedBound, totalScore_pullSix] using hb

end SingleSpectrum.C5Certificate
