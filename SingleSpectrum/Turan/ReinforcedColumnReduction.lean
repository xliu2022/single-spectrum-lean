/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.ReinforcedClass
public import SingleSpectrum.Combinatorics.ColumnReduction
public import SingleSpectrum.Hypergraph.RestrictionMaps
public import SingleSpectrum.Combinatorics.EdgeMatching

/-!
# Transferring reinforced color classes through a product

The recoloring of Claim 7.6 is transferred to the actual suspension-avoidance
class. The only intermediate coloring hypothesis says that nonconstant
columns are illegal; the final product theorem obtains this from the proved
color-count lemma. The first color class is handled on its nonisolated
support and then extended by isolated vertices.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V U C : Type*} [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype C] [DecidableEq C]
  {X : RGraph r V} {Y : RGraph r U}

omit [Fintype C] in
/-- A constant-color rectangle over an edge contains an edge of the
corresponding induced color class of the product. -/
theorem prod_colorClass_edges_nonempty {f : V × U → C} {j : C}
    (hX : X.edges.Nonempty) {e : Finset U} (he : e ∈ Y.edges)
    (hcolor : ∀ y ∈ e, ∀ x, f (x,y) = j) :
    ((X.prod Y).restrict (partitionClass f j)).edges.Nonempty := by
  classical
  obtain ⟨a,ha⟩ := hX
  let σ : a ≃ e := a.equivOfCardEq (by rw [X.uniform a ha, Y.uniform e he])
  have hE := matching_edge_prod ha he σ
  have hsub : (Finset.univ.image (fun x : a => (x.val,(σ x).val))) ⊆ partitionClass f j := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact mem_partitionClass.mpr (hcolor (σ x).val (σ x).property x.val)
  obtain ⟨E,hE',_⟩ := exists_restrict_edge hE hsub
  exact ⟨E,hE'⟩

omit [Fintype C] [DecidableEq C] in
/-- The first projection is surjective on edges if the second factor has
an edge. -/
theorem prodFst_edge_surjective (hY : Y.edges.Nonempty) {e : Finset V}
    (he : e ∈ X.edges) :
    ∃ E ∈ (X.prod Y).edges, E.image Prod.fst = e := by
  classical
  obtain ⟨a,ha⟩ := hY
  let σ : e ≃ a := e.equivOfCardEq (by rw [X.uniform e he,Y.uniform a ha])
  exact ⟨_,matching_edge_prod he ha σ,matching_edge_fst e a σ⟩

omit [Fintype C] [DecidableEq C] in
theorem legal_prod_factor_left {f : V × U → C} {g : V → C}
    (hf : (X.prod Y).LegalColoring f) (hY : Y.edges.Nonempty)
    (hform : ∀ x y, f (x,y) = g x) : X.LegalColoring g := by
  apply hf.descend (prodFst X Y) (fun p => hform p.1 p.2)
  intro e he
  exact prodFst_edge_surjective hY he

end SingleSpectrum.RGraph

namespace SingleSpectrum

open RGraph

variable {W : Type} [DecidableEq W] (F : RGraph 3 W) (k n : ℕ)
  {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {X : RGraph (k+3) V} {Y : RGraph (k+3) U}

/-- The actual class-transfer assertion of Claim 7.6. -/
theorem ReinforcedColoring.reduce_columns [Nonempty V] (hk : 1 ≤ k)
    (hF : F.edges.Nonempty) {f : V × U → Fin (n+1)}
    (hf : ReinforcedColoring F k n (X.prod Y) f)
    (hX : X.TwoCovered) (hno : X.NoIsolatedVertices)
    (hlarge : max (1/2) F.turanDensity < X.lagrangian)
    (hcolumns : ∀ y, ¬ ColumnConstant f y → ¬ X.LegalColoring (fun x => f (x,y))) :
    ReinforcedAvoiding F k n Y := by
  classical
  obtain ⟨g,hg⟩ := exists_legal_column_reduction (by omega) hf.1 hX hno hcolumns
  have hXedges : X.edges.Nonempty := by
    obtain ⟨e,he,_⟩ := hno (Classical.choice (inferInstance : Nonempty V))
    exact ⟨e,he⟩
  have hcolumn {j : Fin (n+1)} {e : Finset (partitionClass g j)}
      (he : e ∈ (Y.restrict (partitionClass g j)).edges) :
      ∀ y ∈ e.image Subtype.val, ∀ x, f (x,y) = j := by
    have hmono : ∀ u ∈ e.image Subtype.val, ∀ v ∈ e.image Subtype.val, g u = g v := by
      intro u hu v hv
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hv
      exact (mem_partitionClass.mp u.property).trans (mem_partitionClass.mp v.property).symm
    intro y hy x
    have h := hg.monochromatic_edges _ (mem_restrict.mp he) hmono y hy x
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact h.trans (mem_partitionClass.mp y.property)
  refine ⟨g,hg.legal,?_,?_⟩
  · let Z := Y.restrict (partitionClass g 0)
    let s : Finset (partitionClass g 0) := Finset.univ.filter (fun y => ∀ x, f (x,y.val) = 0)
    have hs : ∀ e ∈ Z.edges, e ⊆ s := by
      intro e he y hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      exact hcolumn he y.val (Finset.mem_image_of_mem Subtype.val hy)
    let inclusion : Hom (Z.restrict s) Y :=
      (Y.restrictEmbedding (partitionClass g 0)).toHom.comp (Z.restrictEmbedding s).toHom
    let lift : Hom (X.prod (Z.restrict s)) ((X.prod Y).restrict (partitionClass f 0)) :=
      (prodMapHom (Hom.id X) inclusion).codRestrict (partitionClass f 0) (by
        intro p
        apply mem_partitionClass.mpr
        change f (p.1,p.2.val.val) = 0
        exact (Finset.mem_filter.mp p.2.property).2 p.1)
    have hD := hf.2.1.inverse_hom F k lift
    have hD' := hD.remove_factor F k hX ((le_max_left _ _).trans_lt hlarge)
      ((le_max_right _ _).trans_lt hlarge) hF
    exact hD'.of_restrict F k hs hF
  · intro j hj
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have hE := prod_colorClass_edges_nonempty hXedges (mem_restrict.mp he) (hcolumn he)
    rw [hf.2.2 j hj] at hE
    exact Finset.not_nonempty_empty hE

/-- When a product coloring depends on its first coordinate, its structured
classes descend to that factor as soon as suspension avoidance can remove
the second factor. This interface is used with the proved finite-product
removal theorem, not as an extra assumption in Proposition 7.5. -/
theorem ReinforcedColoring.factor_left_of_depends
    {f : V × U → Fin (n+1)} (hf : ReinforcedColoring F k n (X.prod Y) f)
    (hY : Y.edges.Nonempty) {g : V → Fin (n+1)}
    (hform : ∀ x y, f (x,y) = g x)
    (hremove : ∀ {A : Type} [Fintype A] [DecidableEq A] {Z : RGraph (k+3) A},
      SuspensionAvoiding F k (Y.prod Z) → SuspensionAvoiding F k Z) :
    ReinforcedColoring F k n X g := by
  classical
  refine ⟨legal_prod_factor_left hf.1 hY hform,?_,?_⟩
  · let lift := prodRestrictLeftIntoHom X Y (partitionClass g 0) (partitionClass f 0)
      (fun x y => mem_partitionClass.mpr ((hform x.val y).trans (mem_partitionClass.mp x.property)))
    have hD := hf.2.1.inverse_hom F k lift
    exact hremove (hD.inverse_hom F k (prodSwapHom Y (X.restrict (partitionClass g 0))))
  · intro j hj
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    have hXedge := mem_restrict.mp he
    obtain ⟨E,hE,hfst⟩ := prodFst_edge_surjective hY hXedge
    have hsub : E ⊆ partitionClass f j := by
      intro p hp
      have hp' : p.1 ∈ e.image Subtype.val := by
        rw [← hfst]
        exact Finset.mem_image_of_mem Prod.fst hp
      obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hp'
      apply mem_partitionClass.mpr
      rw [hform,← hx]
      exact mem_partitionClass.mp x.property
    obtain ⟨a,ha,_⟩ := exists_restrict_edge hE hsub
    rw [hf.2.2 j hj] at ha
    exact Finset.notMem_empty _ ha

end SingleSpectrum
