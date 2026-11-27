/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.CycleColoring

/-!
# Substitution inside the classes of a legal partition

For a class map `c : V → I`, retain the crossing edges of `H` and replace the
inside of every class by a complete blow-up of `T`.  The resulting vertices
are pairs `(v,w)`.  This realizes the substitution argument in Lemma 5.3
without first concentrating each class mass at a chosen representative.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
  [DecidableEq V] [DecidableEq W] [DecidableEq I]

/-- The vertices of one color class, retaining the original vertex type. -/
def partitionClass (c : V → I) (i : I) : Finset V := Finset.univ.filter (fun v => c v = i)

omit [Fintype I] [DecidableEq V] in
@[simp] theorem mem_partitionClass {c : V → I} {i : I} {v : V} :
    v ∈ partitionClass c i ↔ c v = i := by simp [partitionClass]

/-- Edges meeting three different classes. -/
def crossingSubgraph (H : RGraph 3 V) (c : V → I) : RGraph 3 V where
  edges := H.edges.filter (fun e => (e.image c).card = 3)
  uniform := by intro e he; exact H.uniform e (Finset.mem_filter.mp he).1

omit [Fintype V] [Fintype I] in
@[simp] theorem mem_crossingSubgraph {H : RGraph 3 V} {c : V → I} {e : Finset V} :
    e ∈ (crossingSubgraph H c).edges ↔ e ∈ H.edges ∧ (e.image c).card = 3 := by
  simp [crossingSubgraph]

omit [Fintype V] [Fintype I] in
theorem crossingSubgraph_injOn {H : RGraph 3 V} {c : V → I} {e : Finset V}
    (he : e ∈ (crossingSubgraph H c).edges) : Set.InjOn c (e : Set V) := by
  apply Finset.card_image_iff.mp
  rw [(mem_crossingSubgraph.mp he).2, H.uniform e (mem_crossingSubgraph.mp he).1]

/-- A class is replaced by the blow-up of `T` indexed by its original vertices. -/
def partitionInternal (c : V → I) (T : RGraph 3 W) (i : I) : RGraph 3 (V × W) :=
  (T.samplePullback Prod.snd).induce (partitionClass (fun p : V × W => c p.1) i)

omit [Fintype I] in
@[simp] theorem mem_partitionInternal {c : V → I} {T : RGraph 3 W}
    {i : I} {e : Finset (V × W)} :
    e ∈ (partitionInternal c T i).edges ↔
      e.card = 3 ∧ e.image Prod.snd ∈ T.edges ∧ ∀ p ∈ e, c p.1 = i := by
  simp only [partitionInternal, mem_induce, mem_samplePullback]
  constructor
  · rintro ⟨⟨hc,he⟩,hsub⟩
    exact ⟨hc,he,fun p hp => by simpa only [mem_partitionClass] using hsub hp⟩
  · rintro ⟨hc,he,hcolor⟩
    exact ⟨⟨hc,he⟩,fun p hp => by simpa only [mem_partitionClass] using hcolor p hp⟩

def partitionCrossing (H : RGraph 3 V) (c : V → I) : RGraph 3 (V × W) :=
  (crossingSubgraph H c).samplePullback Prod.fst

omit [Fintype I] in
@[simp] theorem mem_partitionCrossing {H : RGraph 3 V} {c : V → I}
    {e : Finset (V × W)} :
    e ∈ (partitionCrossing (W := W) H c).edges ↔
      e.card = 3 ∧ e.image Prod.fst ∈ H.edges ∧
        (e.image (fun p => c p.1)).card = 3 := by
  simp [partitionCrossing, Finset.image_image, Function.comp_def]

/-- Substitute `T` inside every class and preserve exactly the crossing template. -/
def partitionSubstitution (H : RGraph 3 V) (c : V → I) (T : RGraph 3 W) :
    RGraph 3 (V × W) where
  edges := (Finset.univ.biUnion (fun i => (partitionInternal c T i).edges)) ∪
    (partitionCrossing H c).edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
      exact (partitionInternal c T i).uniform e hi
    · exact (partitionCrossing H c).uniform e he

@[simp] theorem mem_partitionSubstitution {H : RGraph 3 V} {c : V → I}
    {T : RGraph 3 W} {e : Finset (V × W)} :
    e ∈ (partitionSubstitution H c T).edges ↔
      (∃ i, e ∈ (partitionInternal c T i).edges) ∨
        e ∈ (partitionCrossing H c).edges := by
  simp [partitionSubstitution]

omit [Fintype I] in
theorem partitionInternal_pairwise_disjoint (c : V → I) (T : RGraph 3 W)
    {i j : I} (hij : i ≠ j) :
    Disjoint (partitionInternal c T i).edges (partitionInternal c T j).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < e.card by
    rw [(partitionInternal c T i).uniform e he]; decide)
  exact hij (((mem_partitionInternal.mp he).2.2 p hp).symm.trans
    ((mem_partitionInternal.mp he').2.2 p hp))

omit [Fintype I] in
theorem partitionInternal_crossing_disjoint (H : RGraph 3 V) (c : V → I)
    (T : RGraph 3 W) (i : I) :
    Disjoint (partitionInternal c T i).edges (partitionCrossing H c).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hsub : e.image (fun p => c p.1) ⊆ {i} := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    simpa using (mem_partitionInternal.mp he).2.2 p hp
  have hle := Finset.card_le_card hsub
  have hc := (mem_partitionCrossing.mp he').2.2
  simp only [Finset.card_singleton] at hle
  omega

theorem partitionInternal_union_crossing_disjoint (H : RGraph 3 V) (c : V → I)
    (T : RGraph 3 W) :
    Disjoint (Finset.univ.biUnion (fun i => (partitionInternal c T i).edges))
      (partitionCrossing H c).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
  exact Finset.disjoint_left.mp (partitionInternal_crossing_disjoint H c T i) hi he'

theorem partitionSubstitution_legal (H : RGraph 3 V) (c : V → I) (T : RGraph 3 W) :
    (partitionSubstitution H c T).LegalColoring (fun p => c p.1) := by
  intro e he
  rcases mem_partitionSubstitution.mp he with ⟨i,hi⟩ | hc
  · left
    intro p hp q hq
    exact ((mem_partitionInternal.mp hi).2.2 p hp).trans
      ((mem_partitionInternal.mp hi).2.2 q hq).symm
  · right
    apply Finset.card_image_iff.mp
    rw [(mem_partitionCrossing.mp hc).2.2, (mem_partitionCrossing.mp hc).1]

/-- The condition that will be supplied by the defining cycle-component relation. -/
def CycleCopiesMonochromatic (H : RGraph 3 V) (c : V → I) : Prop :=
  ∀ (copy : Embedding tightFiveCycle H) a b, c (copy a) = c (copy b)

omit [Fintype V] [Fintype I] in
theorem no_cycle_hom_crossingSubgraph {H : RGraph 3 V} {c : V → I}
    (hcopies : CycleCopiesMonochromatic H c) :
    ¬ Nonempty (Hom tightFiveCycle (crossingSubgraph H c)) := by
  rintro ⟨g⟩
  let inc : Hom (crossingSubgraph H c) H := inclusion (Finset.filter_subset _ _)
  let copy := (inc.comp g).toEmbedding tightFiveCycle_twoCovered
  have he : ({0,1,2} : Finset (Fin 5)) ∈ tightFiveCycle.edges := by decide
  have hmap := g.map_mem he
  have hcolor : c (g 0) = c (g 1) := hcopies copy 0 1
  have hne : g 0 ≠ g 1 := fun h => (by decide : (0 : Fin 5) ≠ 1)
    ((tightFiveCycle_twoCovered.injective g) h)
  exact hne (crossingSubgraph_injOn hmap
    (Finset.mem_image_of_mem g (by simp))
    (Finset.mem_image_of_mem g (by simp)) hcolor)

/-- This substitution still avoids the tight five-cycle.  The arbitrary-color
cycle classification gives either an internal map to `T`, or a crossing copy
of the cycle in `H`; both are excluded by the hypotheses. -/
theorem no_cycle_hom_partitionSubstitution {H : RGraph 3 V} {c : V → I}
    {T : RGraph 3 W} (hcopies : CycleCopiesMonochromatic H c)
    (hT : ¬ Nonempty (Hom tightFiveCycle T)) :
    ¬ Nonempty (Hom tightFiveCycle (partitionSubstitution H c T)) := by
  rintro ⟨g⟩
  have hlegal := (partitionSubstitution_legal H c T).comp g
  rcases legal_tightFiveCycle_constant_or_injective hlegal with ⟨d,hd⟩ | hinj
  · apply hT
    refine ⟨{ toFun := fun a => (g a).2, map_edge := ?_ }⟩
    intro e he
    have hmap := g.map_mem he
    rcases mem_partitionSubstitution.mp hmap with ⟨i,hi⟩ | hc
    · simpa only [Finset.image_image,Function.comp_def] using
        (mem_partitionInternal.mp hi).2.1
    · have hsub : (e.image g).image (fun p => c p.1) ⊆ {d} := by
        intro j hj
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
        simpa using hd a
      have hle := Finset.card_le_card hsub
      have hc := (mem_partitionCrossing.mp hc).2.2
      simp only [Finset.card_singleton] at hle
      omega
  · let proj : Hom tightFiveCycle H := {
      toFun := fun a => (g a).1
      map_edge := by
        intro e he
        have hmap := g.map_mem he
        rcases mem_partitionSubstitution.mp hmap with ⟨i,hi⟩ | hc
        · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < e.card by
            rw [tightFiveCycle.uniform e he]; decide)
          obtain ⟨b,hb,hba⟩ := Finset.exists_mem_ne
            (show 1 < e.card by rw [tightFiveCycle.uniform e he]; decide) a
          have ha' := (mem_partitionInternal.mp hi).2.2 (g a) (Finset.mem_image_of_mem g ha)
          have hb' := (mem_partitionInternal.mp hi).2.2 (g b) (Finset.mem_image_of_mem g hb)
          exact (hba (hinj (hb'.trans ha'.symm))).elim
        · simpa only [Finset.image_image,Function.comp_def] using
            (mem_partitionCrossing.mp hc).2.1 }
    have hcolor := hcopies (proj.toEmbedding tightFiveCycle_twoCovered) 0 1
    exact (by decide : (0 : Fin 5) ≠ 1) (hinj hcolor)

end SingleSpectrum.RGraph
