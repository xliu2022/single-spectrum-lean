/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Product

/-! # Legal hypergraph colorings: monochromatic or rainbow edges -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V C : Type*} [DecidableEq V]

def LegalColoring (H : RGraph r V) (f : V → C) : Prop :=
  ∀ e ∈ H.edges,
    (∀ u ∈ e, ∀ v ∈ e, f u = f v) ∨ Set.InjOn f (e : Set V)

/-- Pull a legal coloring back along a hypergraph homomorphism. -/
theorem LegalColoring.comp {W : Type*} [DecidableEq W]
    {H : RGraph r V} {K : RGraph r W} {f : W → C}
    (hf : K.LegalColoring f) (g : Hom H K) : H.LegalColoring (fun v => f (g v)) := by
  intro e he
  rcases hf (e.image g) (g.map_mem he) with hm | hr
  · left
    intro u hu v hv
    exact hm _ (Finset.mem_image_of_mem g hu) _ (Finset.mem_image_of_mem g hv)
  · right
    intro u hu v hv hcolor
    apply g.injOn_edge he hu hv
    exact hr (Finset.mem_image_of_mem g hu) (Finset.mem_image_of_mem g hv) hcolor

/-- A coloring descends through a homomorphism which maps some source edge
onto every target edge. -/
theorem LegalColoring.descend {W : Type*} [DecidableEq W]
    {H : RGraph r V} {K : RGraph r W} {f : V → C} {g : W → C}
    (hf : H.LegalColoring f) (p : Hom H K) (hform : ∀ v, f v = g (p v))
    (hsurj : ∀ e ∈ K.edges, ∃ a ∈ H.edges, a.image p = e) : K.LegalColoring g := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := hsurj e he
  rcases hf a ha with hm | hr
  · left
    intro u hu v hv
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    rw [← hform s,← hform t]
    exact hm s hs t ht
  · right
    intro u hu v hv hcolor
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    apply congrArg p
    apply hr hs ht
    simpa only [hform] using hcolor

theorem LegalColoring.propagate {H : RGraph r V} {f : V → C}
    (hf : H.LegalColoring f) {e : Finset V} (he : e ∈ H.edges)
    {u v w : V} (hu : u ∈ e) (hv : v ∈ e) (hw : w ∈ e)
    (huv : u ≠ v) (hcolor : f u = f v) : f w = f u := by
  rcases hf e he with hm | hr
  · exact hm w hw u hu
  · exact (huv (hr hu hv hcolor)).elim

theorem triple_edge_distinct {H : RGraph 3 V} {a b c : V}
    (he : {a,b,c} ∈ H.edges) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hcard := H.uniform _ he
  constructor
  · intro h
    subst b
    by_cases hac : a = c <;> simp_all
  constructor
  · intro h
    subst c
    by_cases hab : a = b <;> simp_all [ne_comm]
  · intro h
    subst c
    by_cases hab : a = b <;> simp_all

theorem LegalColoring.propagate_triple {H : RGraph 3 V} {f : V → C}
    (hf : H.LegalColoring f) {u v w : V} (he : {u,v,w} ∈ H.edges)
    (hcolor : f u = f v) : f w = f u :=
  hf.propagate he (by simp) (by simp) (by simp) (triple_edge_distinct he).1 hcolor

/-- Coordinatewise triples form an edge of the categorical product, provided
there is at least one coordinate. -/
theorem triple_mem_pi {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {H : ∀ i, RGraph 3 (W i)} {x y z : ∀ i, W i}
    (he : ∀ i, {x i,y i,z i} ∈ (H i).edges) : {x,y,z} ∈ (pi H).edges := by
  classical
  let i := Classical.choice (inferInstance : Nonempty ι)
  have hdist := triple_edge_distinct (he i)
  have hxy : x ≠ y := fun h => hdist.1 (congrFun h i)
  have hxz : x ≠ z := fun h => hdist.2.1 (congrFun h i)
  have hyz : y ≠ z := fun h => hdist.2.2 (congrFun h i)
  apply mem_pi.mpr
  refine ⟨by simp [hxy, hxz, hyz], ?_⟩
  intro j
  simpa using he j

end SingleSpectrum.RGraph
