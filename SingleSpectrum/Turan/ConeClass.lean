/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ConeClosure
public import SingleSpectrum.Turan.ProductCriterion

/-! # Admissible cones belong to the closed single-forbidden spectrum

The class consists of actual finite hypergraphs mapping into a cone over the
fixed base after finitely many isolated vertices have been added. Its closure
under inverse homomorphisms, product exclusion, and exact Lagrangian supremum
are proved here. The density bridge and the ordinary Turán upper bound for
`fourEdgeB` remain explicit arguments of the final theorem.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {W : Type} [Fintype W] [DecidableEq W] (Q : RGraph 3 W)

/-- The inverse-homomorphism class of cones over finite isolated extensions
of the fixed base. -/
def ConeClass {V : Type} [Fintype V] [DecidableEq V] (H : RGraph 3 V) : Prop :=
  ∃ s : ℕ, Nonempty (Hom H (Q.addIsolates (Fin s)).cone)

theorem coneClass_homClosed : HomClosed (ConeClass Q) := by
  intro V U _ _ _ _ H T f hT
  obtain ⟨s, ⟨g⟩⟩ := hT
  exact ⟨s, ⟨g.comp f⟩⟩

theorem coneClass_lagrangian_mem_values {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph 3 V} (hH : ConeClass Q H) :
    H.lagrangian ∈ ClassLagrangianValues (ConeClass Q) := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, H.map e.toEmbedding, ?_, ?_⟩
  · exact coneClass_homClosed Q (mapEquivInverse H e).toHom hH
  · exact le_antisymm (mapEquivInverse H e).toHom.lagrangian_le
      (H.mapEmbedding e.toEmbedding).toHom.lagrangian_le

theorem coneClass_values_nonempty : (ClassLagrangianValues (ConeClass Q)).Nonempty := by
  refine ⟨(Q.addIsolates (Fin 0)).cone.lagrangian, ?_⟩
  exact coneClass_lagrangian_mem_values Q ⟨0, ⟨Hom.id _⟩⟩

theorem ConeClass.lagrangian_le {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph 3 V} (hH : ConeClass Q H) :
    H.lagrangian ≤ max (4 / 9) Q.cone.lagrangian := by
  obtain ⟨s, ⟨f⟩⟩ := hH
  exact f.lagrangian_le.trans (cone_addIsolates_lagrangian_le Q)

/-- The exact value from Lemma 3.5 is unchanged by passing to the full
inverse-homomorphism class. -/
theorem coneClass_lagrangian_supremum :
    sSup (ClassLagrangianValues (ConeClass Q)) = max (4 / 9) Q.cone.lagrangian := by
  apply le_antisymm
  · apply csSup_le (coneClass_values_nonempty Q)
    rintro a ⟨n, H, hH, rfl⟩
    exact hH.lagrangian_le Q
  · rw [← sSup_cone_addIsolates_lagrangian Q]
    apply csSup_le (Set.range_nonempty _)
    rintro a ⟨s, rfl⟩
    exact le_csSup (classLagrangianValues_bddAbove _) <|
      coneClass_lagrangian_mem_values Q ⟨s, ⟨Hom.id _⟩⟩

/-- Actual finite products of factors above the target value cannot belong
to the cone class. The finite-index conversion only reindexes coordinates. -/
theorem coneClass_highProductExclusion
    (hB : fourEdgeB.turanDensity ≤ 4 / 9) (hQ : Q.LocallyAdmissible 12) :
    HighProductExclusion (ConeClass Q) (max (4 / 9) Q.cone.lagrangian) := by
  classical
  intro ι _ _ _ V _ _ H hlarge hclass
  obtain ⟨s, ⟨g⟩⟩ := hclass
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let : Nonempty (Fin (Fintype.card ι)) := Fin.pos_iff_nonempty.mp Fintype.card_pos
  have hbound : max (4 / 9) (Q.addIsolates (Fin s)).cone.lagrangian ≤
      max (4 / 9) Q.cone.lagrangian :=
    max_le (le_max_left _ _) (cone_addIsolates_lagrangian_le Q)
  have hlarge' (i : Fin (Fintype.card ι)) :
      max (4 / 9) (Q.addIsolates (Fin s)).cone.lagrangian < (H (e i)).lagrangian :=
    hbound.trans_lt (hlarge (e i))
  exact cone_noHom_pi_of_large hB (hQ.addIsolates (W := Fin s)) hlarge'
    ⟨g.comp (piReindexHom H e)⟩

/-- Theorem 3.1, with exactly the general density--Lagrangian identity and
the finite-configuration Turán bound retained as explicit dependencies. -/
theorem cone_value_mem_closedSingleTuranSpectrum
    (hbridge : DensityLagrangianBridge 3)
    (hB : fourEdgeB.turanDensity ≤ 4 / 9) (hQ : Q.LocallyAdmissible 12) :
    max (4 / 9) Q.cone.lagrangian ∈ closedSingleTuranSpectrum 3 := by
  apply mem_closedSpectrum_of_product_criterion hbridge (ConeClass Q)
    (coneClass_homClosed Q) (coneClass_highProductExclusion Q hB hQ)
    (coneClass_values_nonempty Q) (coneClass_lagrangian_supremum Q)
  · norm_num
  · exact (by norm_num : (0 : ℝ) ≤ 4 / 9).trans (le_max_left _ _)
  · exact max_lt (by norm_num) (Q.cone.lagrangian_lt_one (by decide))

end SingleSpectrum
