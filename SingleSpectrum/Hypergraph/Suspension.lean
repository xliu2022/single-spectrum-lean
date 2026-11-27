/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Data.Fintype.Sum

/-! # Suspensions of triple systems

The same `k` new anchor vertices are added to every base edge. The construction
uses a disjoint sum, so it also covers an empty base type and zero anchors.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def suspensionEdge (k : ℕ) (e : Finset V) : Finset (V ⊕ Fin k) :=
  e.image Sum.inl ∪ Finset.univ.image Sum.inr

@[simp] theorem inl_mem_suspensionEdge (k : ℕ) (e : Finset V) (v : V) :
    Sum.inl v ∈ suspensionEdge k e ↔ v ∈ e := by simp [suspensionEdge]

@[simp] theorem inr_mem_suspensionEdge (k : ℕ) (e : Finset V) (v : Fin k) :
    Sum.inr v ∈ suspensionEdge k e := by simp [suspensionEdge]

theorem suspensionEdge_disjoint (k : ℕ) (e : Finset V) :
    Disjoint (e.image (Sum.inl : V → V ⊕ Fin k)) (Finset.univ.image Sum.inr) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
  simp at hw

@[simp] theorem card_suspensionEdge (k : ℕ) (e : Finset V) :
    (suspensionEdge k e).card = e.card + k := by
  rw [suspensionEdge, Finset.card_union_of_disjoint (suspensionEdge_disjoint k e),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  simp

theorem suspensionEdge_injective (k : ℕ) :
    Function.Injective (suspensionEdge k : Finset V → _) := by
  intro e f h
  ext v
  have hh := congrArg (fun s : Finset (V ⊕ Fin k) => Sum.inl v ∈ s) h
  simpa using hh

/-- The `(k + 3)`-uniform suspension with exactly `k` anchors. -/
def suspension (H : RGraph 3 V) (k : ℕ) : RGraph (k + 3) (V ⊕ Fin k) where
  edges := H.edges.image (suspensionEdge k)
  uniform := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    rw [card_suspensionEdge, H.uniform f hf]
    omega

@[simp] theorem mem_suspension {H : RGraph 3 V} {k : ℕ} {e : Finset (V ⊕ Fin k)} :
    e ∈ (H.suspension k).edges ↔ ∃ f ∈ H.edges, suspensionEdge k f = e := Finset.mem_image

@[simp] theorem card_edges_suspension (H : RGraph 3 V) (k : ℕ) :
    (H.suspension k).edges.card = H.edges.card :=
  Finset.card_image_of_injective _ (suspensionEdge_injective k)

@[simp] theorem suspension_empty (k : ℕ) :
    (empty : RGraph 3 V).suspension k = empty := by ext; simp [suspension]

theorem image_suspensionEdge (k : ℕ) (e : Finset V) (f : V → W) :
    (suspensionEdge k e).image (Sum.map f (fun j => j)) = suspensionEdge k (e.image f) := by
  ext v
  cases v with
  | inl v => simp [suspensionEdge, Finset.image_union, Finset.image_image, Function.comp_def]
  | inr v => simp [suspensionEdge, Finset.image_union, Finset.image_image, Function.comp_def]

/-- A base homomorphism extends by fixing each anchor. -/
def Hom.suspension {H : RGraph 3 V} {K : RGraph 3 W} (f : Hom H K) (k : ℕ) :
    Hom (H.suspension k) (K.suspension k) where
  toFun := Sum.map f (fun j => j)
  map_edge := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_suspension.mp he
    rw [image_suspensionEdge]
    exact mem_suspension.mpr ⟨a.image f, f.map_mem ha, rfl⟩

end SingleSpectrum.RGraph
