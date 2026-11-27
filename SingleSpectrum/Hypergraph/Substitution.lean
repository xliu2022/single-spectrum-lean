/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Fintype.Sigma

/-! # The actual five-part hypergraph construction

Each part retains its internal edges. Every triple meeting three distinct parts
is added. A triple meeting precisely two parts is absent.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Fin 5 → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def internalPart (H : ∀ i, RGraph 3 (V i)) (i : Fin 5) : RGraph 3 (Sigma V) :=
  (H i).map (Function.Embedding.sigmaMk i)

def crossingParts : RGraph 3 (Sigma V) :=
  (complete : RGraph 3 (Fin 5)).samplePullback Sigma.fst

/-- The finite five-part construction underlying Theorem 1.5. -/
def substitution (H : ∀ i, RGraph 3 (V i)) : RGraph 3 (Sigma V) where
  edges := (Finset.univ.biUnion (fun i => (internalPart H i).edges)) ∪
    (crossingParts (V := V)).edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
      exact (internalPart H i).uniform e hi
    · exact crossingParts.uniform e he

@[simp] theorem mem_crossingParts {e : Finset (Sigma V)} :
    e ∈ (crossingParts (V := V)).edges ↔ e.card = 3 ∧ (e.image Sigma.fst).card = 3 := by
  simp [crossingParts]

@[simp] theorem mem_substitution {H : ∀ i, RGraph 3 (V i)} {e : Finset (Sigma V)} :
    e ∈ (substitution H).edges ↔
      (∃ i, e ∈ (internalPart H i).edges) ∨ (e.card = 3 ∧ (e.image Sigma.fst).card = 3) := by
  simp [substitution]

omit [∀ i, Fintype (V i)] in
theorem internalPart_edge_fst (H : ∀ i, RGraph 3 (V i)) (i : Fin 5)
    {e : Finset (Sigma V)} (he : e ∈ (internalPart H i).edges)
    {v : Sigma V} (hv : v ∈ e) : v.fst = i := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  rfl

omit [∀ i, Fintype (V i)] in
theorem internalPart_edges_disjoint (H : ∀ i, RGraph 3 (V i))
    {i j : Fin 5} (hij : i ≠ j) : Disjoint (internalPart H i).edges (internalPart H j).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hpos : 0 < e.card := by rw [(internalPart H i).uniform e he]; norm_num
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact hij ((internalPart_edge_fst H i he hv).symm.trans (internalPart_edge_fst H j he' hv))

theorem internalPart_crossing_disjoint (H : ∀ i, RGraph 3 (V i)) (i : Fin 5) :
    Disjoint (internalPart H i).edges (crossingParts (V := V)).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  have hsub : e.image Sigma.fst ⊆ {i} := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    simpa only [Finset.mem_singleton] using internalPart_edge_fst H i he hv
  have hle := Finset.card_le_card hsub
  have hcard := (mem_crossingParts.mp he').2
  simp only [Finset.card_singleton] at hle
  omega

theorem internal_crossing_disjoint (H : ∀ i, RGraph 3 (V i)) :
    Disjoint (Finset.univ.biUnion (fun i => (internalPart H i).edges))
      (crossingParts (V := V)).edges := by
  apply Finset.disjoint_left.mpr
  intro e he he'
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
  exact Finset.disjoint_left.mp (internalPart_crossing_disjoint H i) hi he'

def internalPartEmbedding (H : ∀ i, RGraph 3 (V i)) (i : Fin 5) :
    Embedding (H i) (substitution H) where
  toFun := Sigma.mk i
  injective := (Function.Embedding.sigmaMk i).injective
  map_edge := by
    intro e he
    apply mem_substitution.mpr
    exact Or.inl ⟨i, Finset.mem_image.mpr ⟨e, he, rfl⟩⟩

end SingleSpectrum.RGraph
