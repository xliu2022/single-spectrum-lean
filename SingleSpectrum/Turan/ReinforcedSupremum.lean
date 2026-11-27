/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.ReinforcedClass
public import SingleSpectrum.Lagrangian.Reinforced
public import SingleSpectrum.Turan.HomAvoidingApproximation

/-! # Exact Lagrangian supremum of the higher-uniformity class

The upper bound comes from a genuine partition of the edge polynomial.
For the lower bound, homomorphism-free triple systems approaching the
specified density are suspended and inserted in the reinforced part.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {W : Type} [DecidableEq W] (F : RGraph 3 W) (k n : ℕ)

theorem reinforcedAvoiding_values_nonempty (hF : F.edges.Nonempty) :
    (ClassLagrangianValues (ReinforcedAvoiding F k n)).Nonempty := by
  refine ⟨0, 0, empty, ?_, lagrangian_empty⟩
  refine ⟨fun _ => 0, ?_, suspensionAvoiding_of_edges_empty F k ?_ hF, ?_⟩
  · intro e he
    simp at he
  · apply Finset.eq_empty_of_forall_notMem
    intro e he
    have h := mem_restrict.mp he
    exact Finset.notMem_empty _ h
  · intro j _
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have h := mem_restrict.mp he
    exact Finset.notMem_empty _ h

theorem reinforcedAvoiding_lagrangian_mem_values {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : ReinforcedAvoiding F k n H) :
    H.lagrangian ∈ ClassLagrangianValues (ReinforcedAvoiding F k n) := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, H.map e.toEmbedding, ?_, ?_⟩
  · exact hH.inverse_hom F k n (mapEquivInverse H e).toHom
  · exact le_antisymm (mapEquivInverse H e).toHom.lagrangian_le
      (H.mapEmbedding e.toEmbedding).toHom.lagrangian_le

/-- Equation (7.5), conditional only on the density--Lagrangian formula for
the specified forbidden triple system. -/
theorem reinforcedAvoiding_lagrangian_supremum (hF : F.edges.Nonempty)
    (hbridge : F.turanDensity = homAvoidingLagrangianSup F) :
    sSup (ClassLagrangianValues (ReinforcedAvoiding F k n)) =
      reinforcedCompleteMaximum (k + 3) n (suspensionFactor k) F.turanDensity := by
  apply le_antisymm
  · apply csSup_le (reinforcedAvoiding_values_nonempty F k n hF)
    rintro a ⟨m, H, hH, rfl⟩
    exact hH.lagrangian_le F k n
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hγ := suspensionFactor_pos k
    obtain ⟨m, T, hm, hT, hnear⟩ := exists_positive_noHom_lagrangian_near F hF hbridge
      (div_pos hε hγ)
    let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hclass := reinforced_mem_reinforcedAvoiding F k n
      (suspension_mem_suspensionAvoiding F k hT)
    have hsup := le_csSup (classLagrangianValues_bddAbove (ReinforcedAvoiding F k n))
      (reinforcedAvoiding_lagrangian_mem_values F k n hclass)
    rw [lagrangian_reinforced_suspension] at hsup
    have hupper := lagrangian_le_turanDensity_of_noHom hT
    have hslope := (reinforcedCompleteMaximum_slope_bounds (k + 3) n hγ.le
      T.lagrangian_nonneg hupper).2
    have hdiff : F.turanDensity - T.lagrangian < ε / suspensionFactor k := by linarith
    have hsmall := (lt_div_iff₀ hγ).mp hdiff
    nlinarith

end SingleSpectrum
