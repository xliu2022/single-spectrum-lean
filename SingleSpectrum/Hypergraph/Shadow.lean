/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.LegalColoring
public import Mathlib.Logic.Relation

/-! # Shadow adjacency and paths -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Distinct vertices are adjacent in the shadow when some hyperedge contains
both of them. -/
def ShadowAdj (H : RGraph r V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e

def ShadowConnected (H : RGraph r V) : Prop :=
  ∀ u v, Relation.ReflTransGen H.ShadowAdj u v

theorem ShadowAdj.symm {H : RGraph r V} {u v : V} (h : H.ShadowAdj u v) :
    H.ShadowAdj v u := by
  obtain ⟨hne, e, he, hu, hv⟩ := h
  exact ⟨hne.symm, e, he, hv, hu⟩

theorem TwoCovered.shadowAdj {H : RGraph r V} (hH : H.TwoCovered)
    {u v : V} (huv : u ≠ v) : H.ShadowAdj u v := ⟨huv, hH huv⟩

theorem TwoCovered.shadowConnected {H : RGraph r V} (hH : H.TwoCovered) :
    H.ShadowConnected := by
  intro u v
  by_cases h : u = v
  · subst v
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hH.shadowAdj h)

/-- A three-edge always has a vertex outside any prescribed pair. -/
theorem exists_vertex_ne_pair_of_edge {H : RGraph 3 V} (hH : H.edges.Nonempty)
    (u v : V) : ∃ w, w ≠ u ∧ w ≠ v := by
  obtain ⟨e, he⟩ := hH
  by_contra h
  push Not at h
  have hsub : e ⊆ {u,v} := by
    intro w _
    by_cases hwu : w = u
    · simp [hwu]
    · simp [h w hwu]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := u) (b := v))
  rw [H.uniform e he] at hcard
  omega

/-- Complete two distinct vertices in a three-edge to its third vertex. -/
theorem exists_triple_of_mem_pair {H : RGraph 3 V} {e : Finset V}
    (he : e ∈ H.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) (huv : u ≠ v) :
    ∃ w, {u,v,w} ∈ H.edges := by
  have hw : ∃ w ∈ e, w ≠ u ∧ w ≠ v := by
    by_contra h
    push Not at h
    have hsub : e ⊆ {u,v} := by
      intro w hw
      by_cases hwu : w = u
      · simp [hwu]
      · simp [h w hw hwu]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := u) (b := v))
    rw [H.uniform e he] at hcard
    omega
  obtain ⟨w, hw, hwu, hwv⟩ := hw
  have hsub : ({u,v,w} : Finset V) ⊆ e := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hcard : ({u,v,w} : Finset V).card = 3 := by
    simp [huv, hwu.symm, hwv.symm]
  have heq : ({u,v,w} : Finset V) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, H.uniform e he])
  exact ⟨w, heq ▸ he⟩

theorem ShadowAdj.exists_triple {H : RGraph 3 V} {u v : V} (h : H.ShadowAdj u v) :
    ∃ w, {u,v,w} ∈ H.edges := by
  obtain ⟨hne, e, he, hu, hv⟩ := h
  exact exists_triple_of_mem_pair he hu hv hne

theorem NoIsolatedVertices.exists_triple {H : RGraph 3 V} (hH : H.NoIsolatedVertices)
    (u : V) : ∃ v w, {u,v,w} ∈ H.edges := by
  obtain ⟨e, he, hu⟩ := hH u
  obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne
    (show 1 < e.card by rw [H.uniform e he]; decide) u
  obtain ⟨w, hw⟩ := exists_triple_of_mem_pair he hu hv hvu.symm
  exact ⟨v, w, hw⟩

theorem NoIsolatedVertices.exists_triple_ending {H : RGraph 3 V}
    (hH : H.NoIsolatedVertices) (w : V) : ∃ u v, {u,v,w} ∈ H.edges := by
  obtain ⟨u,v,he⟩ := hH.exists_triple w
  refine ⟨u,v,?_⟩
  convert he using 1
  ext z
  simp [or_comm, or_left_comm]

theorem triple_mem_prod {W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {H : RGraph 3 V} {K : RGraph 3 W} {a b c : V} {x y z : W}
    (he : {a,b,c} ∈ H.edges) (hf : {x,y,z} ∈ K.edges) :
    {(a,x),(b,y),(c,z)} ∈ (prod H K).edges := by
  have hd := triple_edge_distinct he
  have hab : (a,x) ≠ (b,y) := fun h => hd.1 (congrArg Prod.fst h)
  have hac : (a,x) ≠ (c,z) := fun h => hd.2.1 (congrArg Prod.fst h)
  have hbc : (b,y) ≠ (c,z) := fun h => hd.2.2 (congrArg Prod.fst h)
  apply mem_prod.mpr
  exact ⟨by simp [hab, hac, hbc], by simpa using he, by simpa using hf⟩

/-- Products of two-covered three-graphs with edges have shadow diameter at
most two.  This includes the product remaining after one factor is removed in
Proposition 5.4. -/
theorem pi_shadow_diameter_two {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (H : ∀ i, RGraph 3 (W i)) (hcover : ∀ i, (H i).TwoCovered)
    (hedges : ∀ i, (H i).edges.Nonempty) (x y : ∀ i, W i) :
    ∃ z, (pi H).ShadowAdj x z ∧ (pi H).ShadowAdj z y := by
  classical
  choose z hzx hzy using fun i => exists_vertex_ne_pair_of_edge (hedges i) (x i) (y i)
  have hleft (i : ι) : ∃ t, {x i,z i,t} ∈ (H i).edges :=
    ((hcover i).shadowAdj (hzx i).symm).exists_triple
  have hright (i : ι) : ∃ t, {z i,y i,t} ∈ (H i).edges :=
    ((hcover i).shadowAdj (hzy i)).exists_triple
  choose a ha using hleft
  choose b hb using hright
  let i := Classical.choice (inferInstance : Nonempty ι)
  have hxz : x ≠ z := fun h => hzx i (congrFun h i).symm
  have hzy' : z ≠ y := fun h => hzy i (congrFun h i)
  refine ⟨z, ⟨hxz, {x,z,a}, triple_mem_pi ha, by simp, by simp⟩,
    ⟨hzy', {z,y,b}, triple_mem_pi hb, by simp, by simp⟩⟩

theorem pi_shadowConnected {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (H : ∀ i, RGraph 3 (W i)) (hcover : ∀ i, (H i).TwoCovered)
    (hedges : ∀ i, (H i).edges.Nonempty) : (pi H).ShadowConnected := by
  intro x y
  obtain ⟨z, hxz, hzy⟩ := pi_shadow_diameter_two H hcover hedges x y
  exact (Relation.ReflTransGen.single hxz).trans (Relation.ReflTransGen.single hzy)

end SingleSpectrum.RGraph
