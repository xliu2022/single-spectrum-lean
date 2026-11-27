/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Cone

/-! # Adding isolated vertices and embedding cones

The right summand is retained in the vertex type, and no base edge uses it.
Its vertices nevertheless participate in the apex edges after taking a cone.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

def addIsolates (H : RGraph r V) (W : Type*) [DecidableEq W] : RGraph r (V ⊕ W) :=
  H.map ⟨Sum.inl, Sum.inl_injective⟩

def addIsolatesEmbedding (H : RGraph r V) (W : Type*) [DecidableEq W] :
    Embedding H (H.addIsolates W) := H.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩

@[simp] theorem image_optionMap_liftBaseEdge (e : Finset V) (f : V → W) :
    (liftBaseEdge e).image (Option.map f) = liftBaseEdge (e.image f) := by
  simp [liftBaseEdge, Finset.image_image, Function.comp_def]

@[simp] theorem image_optionMap_apexEdge (e : Finset V) (f : V → W) :
    (apexEdge e).image (Option.map f) = apexEdge (e.image f) := by
  simp [apexEdge]

variable [Fintype V] [Fintype W]

/-- Base embeddings extend to embeddings of the actual cones. -/
def Embedding.cone {H : RGraph 3 V} {K : RGraph 3 W} (f : Embedding H K) :
    Embedding H.cone K.cone where
  toFun := Option.map f
  map_edge := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [image_optionMap_liftBaseEdge, mem_cone_liftBaseEdge]
      exact f.toHom.map_mem ha
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      rw [image_optionMap_apexEdge, mem_cone_apexEdge]
      change (a.image f.toFun).card = 2
      rw [Finset.card_image_of_injective _ f.injective]
      exact (Finset.mem_powersetCard.mp ha).2
  injective := by
    intro x y h
    cases x <;> cases y <;> simp_all
    exact f.injective h

end SingleSpectrum.RGraph
