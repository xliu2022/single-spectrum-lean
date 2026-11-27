/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Data.Fintype.Option

/-! # Cones over finite three-uniform hypergraphs

`none` is the new apex and `some v` retains each original vertex, including
isolated vertices. All pairs of base vertices are joined to the apex.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset

variable {V : Type*} [DecidableEq V]

def liftBaseEdge (e : Finset V) : Finset (Option V) := e.image Option.some

def apexEdge (e : Finset V) : Finset (Option V) := insert none (liftBaseEdge e)

@[simp] theorem none_not_mem_liftBaseEdge (e : Finset V) :
    none ∉ liftBaseEdge e := by simp [liftBaseEdge]

@[simp] theorem some_mem_liftBaseEdge (v : V) (e : Finset V) :
    some v ∈ liftBaseEdge e ↔ v ∈ e := by simp [liftBaseEdge]

@[simp] theorem some_mem_apexEdge (v : V) (e : Finset V) :
    some v ∈ apexEdge e ↔ v ∈ e := by simp [apexEdge]

@[simp] theorem none_mem_apexEdge (e : Finset V) : none ∈ apexEdge e := by
  simp [apexEdge]

theorem liftBaseEdge_injective : Function.Injective (liftBaseEdge : Finset V → _) :=
  Finset.image_injective (Option.some_injective V)

theorem apexEdge_injective : Function.Injective (apexEdge : Finset V → _) := by
  intro e f h
  ext v
  have hh := congrArg (fun s : Finset (Option V) => some v ∈ s) h
  simpa using hh

@[simp] theorem card_liftBaseEdge (e : Finset V) : (liftBaseEdge e).card = e.card :=
  Finset.card_image_of_injective _ (Option.some_injective V)

@[simp] theorem card_apexEdge (e : Finset V) : (apexEdge e).card = e.card + 1 := by
  simp [apexEdge]

variable [Fintype V]

/-- The base triples and all apex–base–base triples. -/
def cone (Q : RGraph 3 V) : RGraph 3 (Option V) where
  edges := Q.edges.image liftBaseEdge ∪ (Finset.univ.powersetCard 2).image apexEdge
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      simpa using Q.uniform f hf
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      simp [(Finset.mem_powersetCard.mp hf).2]

theorem cone_edges_disjoint (Q : RGraph 3 V) :
    Disjoint (Q.edges.image liftBaseEdge)
      ((Finset.univ.powersetCard 2).image (apexEdge : Finset V → _)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hf
  have hn : none ∈ liftBaseEdge a := hb ▸ none_mem_apexEdge b
  exact none_not_mem_liftBaseEdge a hn

@[simp] theorem mem_cone_liftBaseEdge (Q : RGraph 3 V) (e : Finset V) :
    liftBaseEdge e ∈ Q.cone.edges ↔ e ∈ Q.edges := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp h
      exact liftBaseEdge_injective hfe ▸ hf
    · obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h
      exact False.elim (none_not_mem_liftBaseEdge e (hf ▸ none_mem_apexEdge f))
  · intro he
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

@[simp] theorem mem_cone_apexEdge (Q : RGraph 3 V) (e : Finset V) :
    apexEdge e ∈ Q.cone.edges ↔ e.card = 2 := by
  constructor
  · intro he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h
      exact False.elim (none_not_mem_liftBaseEdge f (hf.symm ▸ none_mem_apexEdge e))
    · obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp h
      rw [apexEdge_injective hfe] at hf
      exact (Finset.mem_powersetCard.mp hf).2
  · intro he
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨e, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, he⟩, rfl⟩

theorem card_cone_edges (Q : RGraph 3 V) :
    Q.cone.edges.card = Q.edges.card + (Fintype.card V).choose 2 := by
  change (Q.edges.image liftBaseEdge ∪ (Finset.univ.powersetCard 2).image apexEdge).card = _
  rw [Finset.card_union_of_disjoint (cone_edges_disjoint Q),
    Finset.card_image_of_injective _ liftBaseEdge_injective,
    Finset.card_image_of_injective _ apexEdge_injective]
  simp

def baseIntoCone (Q : RGraph 3 V) : Embedding Q Q.cone where
  toFun := Option.some
  map_edge := by intro e he; exact (mem_cone_liftBaseEdge Q e).mpr he
  injective := Option.some_injective V

theorem cone_mono {Q R : RGraph 3 V} (h : Q.edges ⊆ R.edges) :
    Q.cone.edges ⊆ R.cone.edges :=
  Finset.union_subset_union (Finset.image_subset_image h) le_rfl

end SingleSpectrum.RGraph
