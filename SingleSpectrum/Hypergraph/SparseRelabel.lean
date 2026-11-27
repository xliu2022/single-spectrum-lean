/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Sparsity
public import SingleSpectrum.Turan.Basic

/-! # Sparse hypergraphs under injective relabeling -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem codegree_map_image (H : RGraph 3 V) (f : V ↪ W) (u v : V) :
    (H.map f).codegree (f u) (f v) = H.codegree u v := by
  have hmem (a : Finset V) (w : V) : f w ∈ a.image f ↔ w ∈ a := by
    constructor
    · intro hw
      obtain ⟨z, hz, hzw⟩ := Finset.mem_image.mp hw
      exact f.injective hzw ▸ hz
    · intro hw
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
  unfold codegree
  simp only [Finset.card_filter]
  change (∑ e ∈ H.edges.image (fun a => a.image f),
    if f u ∈ e ∧ f v ∈ e then 1 else 0) = _
  rw [Finset.sum_image (Finset.image_injective f.injective).injOn]
  simp only [hmem]

theorem CodegreeLe.map {H : RGraph 3 V} {k : ℕ} (hH : H.CodegreeLe k)
    (f : V ↪ W) : (H.map f).CodegreeLe k := by
  classical
  intro u v huv
  by_cases hu : u ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hu
    by_cases hv : v ∈ Set.range f
    · obtain ⟨v, rfl⟩ := hv
      rw [codegree_map_image]
      exact hH (fun h => huv (congrArg f h))
    · have hz : (H.map f).codegree (f u) v = 0 := by
        simp only [codegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hmem
        obtain ⟨a, _, rfl⟩ := mem_map.mp he
        obtain ⟨z, _, h⟩ := Finset.mem_image.mp hmem.2
        exact hv ⟨z, h⟩
      rw [hz]
      exact Nat.zero_le _
  · have hz : (H.map f).codegree u v = 0 := by
      simp only [codegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hmem
      obtain ⟨a, _, rfl⟩ := mem_map.mp he
      obtain ⟨z, _, h⟩ := Finset.mem_image.mp hmem.1
      exact hu ⟨z, h⟩
    rw [hz]
    exact Nat.zero_le _

variable [Fintype V]

def mapPreimage (f : V ↪ W) (s : Finset W) : Finset V :=
  Finset.univ.filter (fun v => f v ∈ s)

omit [DecidableEq V] in
@[simp] theorem mem_mapPreimage {f : V ↪ W} {s : Finset W} {v : V} :
    v ∈ mapPreimage f s ↔ f v ∈ s := by simp [mapPreimage]

omit [DecidableEq V] in
theorem card_mapPreimage_le (f : V ↪ W) (s : Finset W) :
    (mapPreimage f s).card ≤ s.card := by
  have hi : (mapPreimage f s).image f ⊆ s := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact mem_mapPreimage.mp hv
  have hc := Finset.card_le_card hi
  rwa [Finset.card_image_of_injective _ f.injective] at hc

theorem induce_map (H : RGraph r V) (f : V ↪ W) (s : Finset W) :
    (H.map f).induce s = (H.induce (mapPreimage f s)).map f := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hes⟩ := mem_induce.mp he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    refine mem_map.mpr ⟨a, mem_induce.mpr ⟨ha, ?_⟩, rfl⟩
    intro v hv
    apply mem_mapPreimage.mpr
    exact hes (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · intro he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    obtain ⟨ha, has⟩ := mem_induce.mp ha
    refine mem_induce.mpr ⟨mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    exact mem_mapPreimage.mp (has hv)

theorem LocallyAdmissible.map {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) (f : V ↪ W) : (H.map f).LocallyAdmissible m := by
  refine ⟨hH.1.map f, ?_⟩
  intro s hs hsm
  rw [induce_map, card_edges_map]
  have hc := card_mapPreimage_le f s
  by_cases ht : 2 ≤ (mapPreimage f s).card
  · exact (hH.2 _ ht (hc.trans hsm)).trans (Nat.sub_le_sub_right hc 2)
  · have he : (H.induce (mapPreimage f s)).edges = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he, hes⟩ := mem_induce.mp he
      have hcard := Finset.card_le_card hes
      rw [H.uniform e he] at hcard
      omega
    rw [he]
    exact Nat.zero_le _

end SingleSpectrum.RGraph
