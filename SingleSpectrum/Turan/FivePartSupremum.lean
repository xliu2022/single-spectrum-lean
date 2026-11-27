/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.FivePartProduct
public import SingleSpectrum.Turan.HomAvoidingApproximation

/-!
# Exact Lagrangian supremum of the five-part avoidance class

The upper bound uses the proved no-homomorphism density bound.  The reverse
bound explicitly assumes the density--Lagrangian identity for the five input
forbidden graphs, and realizes approximations by the actual substitution.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {U : Fin 5 → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
  (F : ∀ j, RGraph 3 (U j))

omit [∀ j, Fintype (U j)] in
theorem fivePartClass_values_nonempty (hF : ∀ j, (F j).edges.Nonempty) :
    (ClassLagrangianValues (FivePartAvoiding F)).Nonempty := by
  refine ⟨0,0,empty,?_,lagrangian_empty⟩
  refine ⟨fun _ => 0,?_,?_⟩
  · intro e he
    simp at he
  · intro j hj
    obtain ⟨φ,_⟩ := hj
    obtain ⟨e,he⟩ := hF j
    have h := φ.map_mem he
    simp at h

omit [∀ j, Fintype (U j)] in
theorem fivePartClass_lagrangian_mem_values {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph 3 V} (hH : FivePartAvoiding F H) :
    H.lagrangian ∈ ClassLagrangianValues (FivePartAvoiding F) := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V,H.map e.toEmbedding,?_,?_⟩
  · exact hH.inverse_hom F (mapEquivInverse H e).toHom
  · exact le_antisymm (mapEquivInverse H e).toHom.lagrangian_le
      (H.mapEmbedding e.toEmbedding).toHom.lagrangian_le

omit [∀ j, Fintype (U j)] in
/-- Equation (5.2), with the general density--Lagrangian bridge for the five
forbidden inputs made explicit. -/
theorem fivePartClass_lagrangian_supremum (hF : ∀ j, (F j).edges.Nonempty)
    (hbridge : ∀ j, (F j).turanDensity = homAvoidingLagrangianSup (F j)) :
    sSup (ClassLagrangianValues (FivePartAvoiding F)) =
      fivePart (fun j => (F j).turanDensity) := by
  apply le_antisymm
  · apply csSup_le (fivePartClass_values_nonempty F hF)
    rintro a ⟨n,T,hT,rfl⟩
    exact hT.lagrangian_le_fivePart F
  · apply le_of_forall_pos_le_add
    intro ε hε
    choose n T hn hT hnear using fun j =>
      exists_positive_noHom_lagrangian_near (F j) (hF j) (hbridge j) hε
    let : ∀ j, Nonempty (Fin (n j)) := fun j => Fin.pos_iff_nonempty.mp (hn j)
    have hclass := substitution_fivePartAvoiding F T hT
    have hvalue := fivePartClass_lagrangian_mem_values F hclass
    have hsup : (substitution T).lagrangian ≤
        sSup (ClassLagrangianValues (FivePartAvoiding F)) :=
      le_csSup (classLagrangianValues_bddAbove _) hvalue
    have hclose : |fivePart (fun j => (F j).turanDensity) -
        fivePart (fun j => (T j).lagrangian)| ≤ ε := by
      apply fivePart_abs_sub_le hε.le
      intro j
      have hupper := lagrangian_le_turanDensity_of_noHom (hT j)
      exact abs_le.mpr ⟨by linarith [hnear j],by linarith [hnear j]⟩
    rw [← lagrangian_substitution T] at hclose
    have h := (abs_le.mp hclose).2
    linarith

end SingleSpectrum
