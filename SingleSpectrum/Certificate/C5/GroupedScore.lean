/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.TwoRootGrouping
public import SingleSpectrum.Certificate.C5.TwoRootKernel
public import SingleSpectrum.Certificate.C5.FastScore
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-! # A score with 45 two-root evaluations

The zero-root and four-root terms retain the original 720 rows.  The two-root
term uses exactly 45 canonical role tuples, with a proved multiplicity of 16.
The final equality is valid for every twenty-bit graph code.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open scoped BigOperators

def twoRootTerm (b : BitVec 20) (p : Fin 20 → Fin 20) : ℤ :=
  fastKernel1 (fastSelect4 b (p ∘ rootFourIndices))
    (fastSelect4 b (p ∘ rightFourIndices))

def twoRootCanonicalTerm (b : BitVec 20) (c : Fin 45) : ℤ :=
  twoRootBooleanKernel (fun k => b.getLsbD (twoRootCanonicalIndex c k))

private theorem twoRoot_role_left : ∀ i : Fin 4,
    twoRootRoleIndices (twoRootLeftRole i) = rootFourIndices i := by
  decide +kernel

private theorem twoRoot_role_right : ∀ i : Fin 4,
    twoRootRoleIndices (twoRootRightRole i) = rightFourIndices i := by
  decide +kernel

theorem twoRootTerm_eq_boolean (b : BitVec 20) (p : Fin 20 → Fin 20) :
    twoRootTerm b p =
      twoRootBooleanKernel (fun k => b.getLsbD (p (twoRootRoleIndices k))) := by
  simp only [twoRootTerm, twoRootBooleanKernel, fastSelect4,
    Function.comp_apply, twoRoot_role_left, twoRoot_role_right]

theorem twoRootTerm_eq_canonical (b : BitVec 20) (p : Fin 720) :
    twoRootTerm b (twoRootOriginalMap p) = twoRootCanonicalTerm b (twoRootClass p) := by
  rw [twoRootTerm_eq_boolean]
  have hx : (fun k => b.getLsbD (twoRootOriginalMap p (twoRootRoleIndices k))) =
      (fun k => b.getLsbD (twoRootCanonicalIndex (twoRootClass p)
        (twoRootRole (twoRootSymmetry p) k))) := by
    funext k
    rw [twoRoot_role_transport]
  rw [hx]
  exact twoRootBooleanKernel_invariant (twoRootSymmetry p)
    (fun k => b.getLsbD (twoRootCanonicalIndex (twoRootClass p) k))

private theorem sum_map_eq_fin_sum {α : Type*} {n : ℕ} (l : List α)
    (h : l.length = n) (f : α → ℤ) :
    (l.map f).sum = ∑ i : Fin n,
      f (l.get ⟨i.val, by rw [h]; exact i.isLt⟩) := by
  subst n
  change (l.map f).sum = ∑ i : Fin l.length, f (l.get i)
  rw [← Fin.sum_ofFn, List.ofFn_comp', List.ofFn_get]

theorem twoRootTerm_sum_eq_fin_sum (b : BitVec 20) :
    (permutationEdgeMaps.map (twoRootTerm b)).sum =
      ∑ p : Fin 720, twoRootTerm b (twoRootOriginalMap p) := by
  change ((permutationPackedRows.map packedPermutationEdgeMap).map
    (twoRootTerm b)).sum = _
  rw [List.map_map]
  exact sum_map_eq_fin_sum permutationPackedRows twoRoot_permutationPackedRows_length
    (fun row => twoRootTerm b (packedPermutationEdgeMap row))

theorem twoRootTerm_sum_grouped (b : BitVec 20) :
    (permutationEdgeMaps.map (twoRootTerm b)).sum =
      16 * ((List.finRange 45).map (twoRootCanonicalTerm b)).sum := by
  rw [twoRootTerm_sum_eq_fin_sum]
  calc
    (∑ p : Fin 720, twoRootTerm b (twoRootOriginalMap p)) =
        ∑ x : Fin 45 × Fin 16, twoRootCanonicalTerm b x.1 := by
      refine Fintype.sum_equiv twoRootGroupingEquiv _ _ ?_
      intro p
      exact twoRootTerm_eq_canonical b p
    _ = 16 * ∑ c : Fin 45, twoRootCanonicalTerm b c := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      rw [← Finset.mul_sum]
    _ = _ := by rw [Fin.sum_univ_def]

def groupedBaseTerm (b : BitVec 20) (p : Fin 20 → Fin 20) : ℤ :=
  fastKernel0 (edgeBit b (p 0)) (edgeBit b (p 19))

def groupedFourRootTerm (b : BitVec 20) (p : Fin 20 → Fin 20) : ℤ :=
  fastFourRootKernel (fastSelect4 b (p ∘ rootFourIndices))
    (fastSelect6 b (p ∘ leftExtensionIndices))
    (fastSelect6 b (p ∘ rightExtensionIndices))

/-- One 720-row pass for the base and four-root terms, plus 45 two-root terms. -/
def groupedCodeScore (b : BitVec 20) : ℤ :=
  (permutationEdgeMaps.map (fun p => groupedBaseTerm b p + groupedFourRootTerm b p)).sum +
    16 * ((List.finRange 45).map (twoRootCanonicalTerm b)).sum

theorem codeScore_eq_grouped (b : BitVec 20) : codeScore b = groupedCodeScore b := by
  rw [codeScore_eq_fast]
  unfold fastCodeScore groupedCodeScore
  change (permutationEdgeMaps.map (fun p => groupedBaseTerm b p + twoRootTerm b p +
    groupedFourRootTerm b p)).sum = _
  simp only [List.sum_map_add]
  rw [twoRootTerm_sum_grouped]
  exact add_right_comm _ _ _

end SingleSpectrum.C5Certificate
