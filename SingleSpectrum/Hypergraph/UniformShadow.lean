/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic

/-! # Uniform shadows

The `s`-uniform shadow contains every `s`-set lying in an original edge.
This is distinct from the binary shadow adjacency relation.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

def uniformShadow (H : RGraph r V) (s : ℕ) : RGraph s V where
  edges := H.edges.biUnion (fun e => e.powersetCard s)
  uniform := by
    intro p hp
    obtain ⟨e, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_powersetCard.mp hp).2

@[simp] theorem mem_uniformShadow {H : RGraph r V} {s : ℕ} {p : Finset V} :
    p ∈ (H.uniformShadow s).edges ↔ ∃ e ∈ H.edges, p ⊆ e ∧ p.card = s := by
  simp [uniformShadow, Finset.mem_powersetCard]

@[simp] theorem uniformShadow_self (H : RGraph r V) : H.uniformShadow r = H := by
  ext p
  constructor
  · intro hp
    obtain ⟨e, he, hpe, hpc⟩ := mem_uniformShadow.mp hp
    have hp_eq : p = e := Finset.eq_of_subset_of_card_le hpe (by rw [H.uniform e he, hpc])
    exact hp_eq ▸ he
  · intro hp
    exact mem_uniformShadow.mpr ⟨p, hp, Finset.Subset.refl _, H.uniform p hp⟩

theorem uniformShadow_mono {H K : RGraph r V} (hHK : H.edges ⊆ K.edges) (s : ℕ) :
    (H.uniformShadow s).edges ⊆ (K.uniformShadow s).edges := by
  intro p hp
  obtain ⟨e, he, hpe, hpc⟩ := mem_uniformShadow.mp hp
  exact mem_uniformShadow.mpr ⟨e, hHK he, hpe, hpc⟩

theorem uniformShadow_linkAt_subset (H : RGraph (r + 1) V) (v : V) (s : ℕ) :
    ((H.linkAt v).uniformShadow s).edges ⊆ (H.uniformShadow s).edges := by
  intro p hp
  obtain ⟨e, he, hpe, hpc⟩ := mem_uniformShadow.mp hp
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  exact mem_uniformShadow.mpr ⟨f, (Finset.mem_filter.mp hf).1,
    hpe.trans (Finset.erase_subset _ _), hpc⟩

/-- A homomorphism of uniform hypergraphs induces a homomorphism of their
uniform shadows because it is injective on each original edge. -/
def Hom.uniformShadow {H : RGraph r V} {K : RGraph r W} (f : Hom H K) (s : ℕ) :
    Hom (H.uniformShadow s) (K.uniformShadow s) where
  toFun := f
  map_edge := by
    intro p hp
    obtain ⟨e, he, hpe, hpc⟩ := mem_uniformShadow.mp hp
    refine mem_uniformShadow.mpr ⟨e.image f, f.map_mem he,
      Finset.image_subset_image hpe, ?_⟩
    rw [Finset.card_image_of_injOn ((f.injOn_edge he).mono hpe), hpc]

end SingleSpectrum.RGraph
