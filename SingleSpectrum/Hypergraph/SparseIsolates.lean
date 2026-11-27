/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Isolates
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import SingleSpectrum.Hypergraph.Sparsity

/-! # Local admissibility survives adding isolated vertices -/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset

variable {r : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem addIsolates_edges_card (H : RGraph r V) :
    (H.addIsolates W).edges.card = H.edges.card := by
  change (H.edges.image (fun e => e.image (Sum.inl : V → V ⊕ W))).card = _
  exact Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective)

theorem inr_not_mem_addIsolates_edge {H : RGraph r V} {e : Finset (V ⊕ W)}
    (he : e ∈ (H.addIsolates W).edges) (w : W) : Sum.inr w ∉ e := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  simp

@[simp] theorem triple_mem_addIsolates {H : RGraph 3 V} (u v w : V) :
    {Sum.inl u, Sum.inl v, Sum.inl w} ∈ (H.addIsolates W).edges ↔ {u, v, w} ∈ H.edges := by
  change {Sum.inl u, Sum.inl v, Sum.inl w} ∈ (H.map ⟨Sum.inl, Sum.inl_injective⟩).edges ↔ _
  constructor
  · intro h
    obtain ⟨e, he, heq⟩ := mem_map.mp h
    have hm : e.image (Sum.inl : V → V ⊕ W) = ({u, v, w} : Finset V).image Sum.inl := by
      simpa using heq
    exact Finset.image_injective Sum.inl_injective hm ▸ he
  · intro he
    exact mem_map.mpr ⟨{u, v, w}, he, by simp⟩

@[simp] theorem codegree_addIsolates_inl (H : RGraph 3 V) (u v : V) :
    (H.addIsolates W).codegree (Sum.inl u) (Sum.inl v) = H.codegree u v := by
  unfold codegree
  simp only [Finset.card_filter]
  change (∑ e ∈ H.edges.image (fun a => a.image (Sum.inl : V → V ⊕ W)),
    if Sum.inl u ∈ e ∧ Sum.inl v ∈ e then 1 else 0) = _
  rw [Finset.sum_image (Finset.image_injective Sum.inl_injective).injOn]
  simp

theorem codegree_addIsolates_inr_left (H : RGraph 3 V) (u : W) (v : V ⊕ W) :
    (H.addIsolates W).codegree (Sum.inr u) v = 0 := by
  simp only [codegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmem
  exact False.elim (inr_not_mem_addIsolates_edge he u hmem.1)

theorem codegree_addIsolates_inr_right (H : RGraph 3 V) (u : V ⊕ W) (v : W) :
    (H.addIsolates W).codegree u (Sum.inr v) = 0 := by
  simp only [codegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hmem
  exact inr_not_mem_addIsolates_edge he v hmem.2

theorem CodegreeLe.addIsolates {H : RGraph 3 V} {k : ℕ} (hH : H.CodegreeLe k) :
    (H.addIsolates W).CodegreeLe k := by
  intro u v huv
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      rw [codegree_addIsolates_inl]
      exact hH (fun h => huv (congrArg Sum.inl h))
    | inr v => rw [codegree_addIsolates_inr_right]; exact Nat.zero_le _
  | inr u => rw [codegree_addIsolates_inr_left]; exact Nat.zero_le _

variable [Fintype V]

def oldVertexSubset (s : Finset (V ⊕ W)) : Finset V :=
  Finset.univ.filter (fun v => Sum.inl v ∈ s)

@[simp] theorem mem_oldVertexSubset {s : Finset (V ⊕ W)} {v : V} :
    v ∈ oldVertexSubset s ↔ Sum.inl v ∈ s := by simp [oldVertexSubset]

theorem card_oldVertexSubset_le (s : Finset (V ⊕ W)) : (oldVertexSubset s).card ≤ s.card := by
  have hi : (oldVertexSubset s).image Sum.inl ⊆ s := by
    intro z hz
    obtain ⟨v, hv, hvz⟩ := Finset.mem_image.mp hz
    subst z
    exact mem_oldVertexSubset.mp hv
  have hc := Finset.card_le_card hi
  rwa [Finset.card_image_of_injective _ Sum.inl_injective] at hc

theorem induce_addIsolates (H : RGraph r V) (s : Finset (V ⊕ W)) :
    (H.addIsolates W).induce s = (H.induce (oldVertexSubset s)).addIsolates W := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hes⟩ := mem_induce.mp he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    refine mem_map.mpr ⟨a, mem_induce.mpr ⟨ha, ?_⟩, rfl⟩
    intro v hv
    apply mem_oldVertexSubset.mpr
    exact hes (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  · intro he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    obtain ⟨ha, has⟩ := mem_induce.mp ha
    refine mem_induce.mpr ⟨mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    intro z hz
    obtain ⟨v, hv, hvz⟩ := Finset.mem_image.mp hz
    subst z
    exact mem_oldVertexSubset.mp (has hv)

/-- Adding any finite set of isolates preserves the paper's local conditions. -/
theorem LocallyAdmissible.addIsolates {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) : (H.addIsolates W).LocallyAdmissible m := by
  refine ⟨hH.1.addIsolates, ?_⟩
  intro s hs hsm
  rw [induce_addIsolates, addIsolates_edges_card]
  have hc := card_oldVertexSubset_le s
  by_cases ht : 2 ≤ (oldVertexSubset s).card
  · exact (hH.2 _ ht (hc.trans hsm)).trans (Nat.sub_le_sub_right hc 2)
  · have he : (H.induce (oldVertexSubset s)).edges = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he, hes⟩ := mem_induce.mp he
      have hcard := Finset.card_le_card hes
      rw [H.uniform e he] at hcard
      omega
    rw [he]
    exact Nat.zero_le _

end SingleSpectrum.RGraph
