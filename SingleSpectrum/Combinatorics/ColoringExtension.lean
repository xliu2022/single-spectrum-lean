/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.SmallConfigurations
public import SingleSpectrum.Hypergraph.Shadow

/-!
# Extending a rainbow cycle column through a product

This file proves Lemma 5.2 for actual hypergraphs and their binary categorical
product.  Shadow connectivity is represented by finite reflexive-transitive
paths, so each propagation step is explicit.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {X : RGraph 3 V} {Y : RGraph 3 W} {f : V × W → Fin 5}

/-- Two adjacent columns agree on a rainbow copy of the tight five-cycle. -/
theorem legal_prod_cycle_column_step
    (hf : (X.prod Y).LegalColoring f) (copy : RGraph.Embedding tightFiveCycle X)
    {y y' : W} (hyy' : Y.ShadowAdj y y')
    (hcolumn : Function.Injective (fun a : Fin 5 => f (copy a,y))) :
    ∀ a : Fin 5, f (copy a,y') = f (copy a,y) := by
  have hsurj := hcolumn.surjective_of_finite (Equiv.refl (Fin 5))
  obtain ⟨y'', hYedge⟩ := hyy'.exists_triple
  intro v
  by_contra hv
  obtain ⟨u, hu⟩ := hsurj (f (copy v,y'))
  have huv : u ≠ v := by
    intro h
    subst u
    exact hv hu.symm
  obtain ⟨w, u', hu'u, hCedge, hCedge'⟩ := tightCycle_repeated_pair u v huv
  have hXedge : {copy u,copy v,copy w} ∈ X.edges := by
    simpa using copy.toHom.map_mem hCedge
  have hXedge' : {copy u',copy v,copy w} ∈ X.edges := by
    simpa using copy.toHom.map_mem hCedge'
  have hw : f (copy w,y'') = f (copy u,y) :=
    hf.propagate_triple (RGraph.triple_mem_prod hXedge hYedge) hu
  have hprod' := RGraph.triple_mem_prod hXedge' hYedge
  have hne : (copy v,y') ≠ (copy w,y'') := fun h =>
    (RGraph.triple_edge_distinct hYedge).2.2 (congrArg Prod.snd h)
  have hu' : f (copy u',y) = f (copy v,y') :=
    hf.propagate hprod' (by simp) (by simp) (by simp) hne (hu.symm.trans hw.symm)
  exact hu'u (hcolumn (hu'.trans hu.symm))

/-- Propagate the rainbow column along a finite shadow path. -/
theorem legal_prod_cycle_columns_along_path
    (hf : (X.prod Y).LegalColoring f) (copy : RGraph.Embedding tightFiveCycle X)
    {y₀ y : W} (hpath : Relation.ReflTransGen Y.ShadowAdj y₀ y)
    (hcolumn : Function.Injective (fun a : Fin 5 => f (copy a,y₀))) :
    ∀ a : Fin 5, f (copy a,y) = f (copy a,y₀) := by
  induction hpath with
  | refl => intro a; rfl
  | @tail y z hpath hyz ih =>
    have hcoly : Function.Injective (fun a : Fin 5 => f (copy a,y)) := by
      intro a b hab
      exact hcolumn ((ih a).symm.trans (hab.trans (ih b)))
    have hstep := legal_prod_cycle_column_step hf copy hyz hcoly
    intro a
    exact (hstep a).trans (ih a)

/-- A constant row propagates the color of another row across a shadow edge,
provided the two vertices of the first factor share a hyperedge. -/
theorem legal_prod_row_step
    (hf : (X.prod Y).LegalColoring f) {x u z : V} (hXedge : {x,u,z} ∈ X.edges)
    {y y' : W} (hyy' : Y.ShadowAdj y y') {j : Fin 5}
    (hrow : ∀ w : W, f (u,w) = j) (hxy : f (x,y) = j) : f (x,y') = j := by
  obtain ⟨y'', hYedge⟩ := hyy'.exists_triple
  have hz : f (z,y'') = j :=
    (hf.propagate_triple (RGraph.triple_mem_prod hXedge hYedge)
      (hxy.trans (hrow y').symm)).trans hxy
  have hYedge' : {y',y,y''} ∈ Y.edges := by
    simpa only [Finset.insert_comm] using hYedge
  have hprod' := RGraph.triple_mem_prod hXedge hYedge'
  have hne : (u,y) ≠ (z,y'') := fun h =>
    (RGraph.triple_edge_distinct hYedge).2.1 (congrArg Prod.snd h)
  have hx' : f (x,y') = f (u,y) :=
    hf.propagate hprod' (by simp) (by simp) (by simp) hne ((hrow y).trans hz.symm)
  exact hx'.trans (hrow y)

/-- Lemma 5.2: a legal five-coloring of `X × Y` which is rainbow on one cycle
column depends only on the `X` coordinate.  All graph hypotheses refer to the
actual binary categorical product and the actual tight-five-cycle copy. -/
theorem legal_prod_depends_on_first_coordinate
    (hf : (X.prod Y).LegalColoring f) (hX : X.TwoCovered) (hY : Y.ShadowConnected)
    (copy : RGraph.Embedding tightFiveCycle X) (y₀ : W)
    (hcolumn : Function.Injective (fun a : Fin 5 => f (copy a,y₀))) :
    ∀ x y, f (x,y) = f (x,y₀) := by
  have hrows (a : Fin 5) (y : W) : f (copy a,y) = f (copy a,y₀) :=
    legal_prod_cycle_columns_along_path hf copy (hY y₀ y) hcolumn a
  have hsurj := hcolumn.surjective_of_finite (Equiv.refl (Fin 5))
  intro x y
  obtain ⟨a, ha⟩ := hsurj (f (x,y₀))
  by_cases hxa : x = copy a
  · subst x
    exact hrows a y
  obtain ⟨e, he, hxe, hae⟩ := hX hxa
  obtain ⟨z, hXedge⟩ := RGraph.exists_triple_of_mem_pair he hxe hae hxa
  have hrow (w : W) : f (copy a,w) = f (x,y₀) := (hrows a w).trans ha
  have hpath := hY y₀ y
  induction hpath with
  | refl => rfl
  | @tail y z hpath hyz ih =>
    exact legal_prod_row_step hf hXedge hyz hrow ih

end SingleSpectrum
