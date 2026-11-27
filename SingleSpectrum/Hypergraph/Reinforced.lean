/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.TemplateSubstitution
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Sum

/-! # A complete crossing construction with one reinforced part

The first part contains `H`; each other part contains one new vertex. All
edges meeting distinct parts are added. This is the actual construction in
equation (7.5), for arbitrary uniformity.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

def reinforcedColor : V ⊕ Fin n → Fin (n + 1) := Sum.elim (fun _ => 0) Fin.succ

omit [Fintype V] [DecidableEq V] in
@[simp] theorem reinforcedColor_inl (v : V) :
    reinforcedColor (n := n) (Sum.inl v) = 0 := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem reinforcedColor_inr (i : Fin n) :
    reinforcedColor (V := V) (Sum.inr i) = i.succ := rfl

def reinforced (H : RGraph r V) (n : ℕ) : RGraph r (V ⊕ Fin n) where
  edges := (H.map ⟨Sum.inl, Sum.inl_injective⟩).edges ∪
    ((complete : RGraph r (Fin (n + 1))).samplePullback reinforcedColor).edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (H.map ⟨Sum.inl, Sum.inl_injective⟩).uniform e he
    · exact ((complete : RGraph r (Fin (n + 1))).samplePullback reinforcedColor).uniform e he

@[simp] theorem mem_reinforced {H : RGraph r V} {e : Finset (V ⊕ Fin n)} :
    e ∈ (reinforced H n).edges ↔
      (∃ a ∈ H.edges, a.image Sum.inl = e) ∨
      (e.card = r ∧ (e.image reinforcedColor).card = r) := by
  simp [reinforced]

omit [Fintype V] in
theorem reinforced_internal_color {H : RGraph r V} {e : Finset (V ⊕ Fin n)}
    (he : ∃ a ∈ H.edges, a.image Sum.inl = e) {v : V ⊕ Fin n} (hv : v ∈ e) :
    reinforcedColor v = 0 := by
  obtain ⟨a, _, rfl⟩ := he
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  rfl

theorem reinforced_internal_crossing_disjoint (H : RGraph r V) (hr : 2 ≤ r) :
    Disjoint (H.map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin n)).edges
      ((complete : RGraph r (Fin (n + 1))).samplePullback reinforcedColor).edges := by
  apply Finset.disjoint_left.mpr
  intro e he hc
  have hsub : e.image reinforcedColor ⊆ {0} := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    simpa only [Finset.mem_singleton] using reinforced_internal_color (mem_map.mp he) hv
  have hcard := Finset.card_le_card hsub
  have hc' := mem_complete.mp (mem_samplePullback.mp hc).2
  simp only [Finset.card_singleton] at hcard
  omega

theorem reinforced_legal (H : RGraph r V) :
    (reinforced H n).LegalColoring reinforcedColor := by
  intro e he
  rcases mem_reinforced.mp he with hi | hc
  · exact Or.inl (fun u hu v hv =>
      (reinforced_internal_color hi hu).trans (reinforced_internal_color hi hv).symm)
  · right
    exact Finset.card_image_iff.mp (hc.2.trans hc.1.symm)

theorem reinforced_mono_edge_internal {H : RGraph r V} (hr : 2 ≤ r)
    {e : Finset (V ⊕ Fin n)} (he : e ∈ (reinforced H n).edges)
    {j : Fin (n + 1)} (hc : ∀ v ∈ e, reinforcedColor v = j) :
    (∃ a ∈ H.edges, a.image Sum.inl = e) ∧ j = 0 := by
  have hn : e.Nonempty := Finset.card_pos.mp (by rw [(reinforced H n).uniform e he]; omega)
  have hi : ∃ a ∈ H.edges, a.image Sum.inl = e := by
    rcases mem_reinforced.mp he with hi | hx
    · exact hi
    · have hsub : e.image reinforcedColor ⊆ {j} := by
        intro i hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
        simpa only [Finset.mem_singleton] using hc v hv
      have hh := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hh
      omega
  obtain ⟨v, hv⟩ := hn
  exact ⟨hi, (hc v hv).symm.trans (reinforced_internal_color hi hv)⟩

def reinforcedBaseVertex (v : partitionClass (reinforcedColor (V := V) (n := n)) 0) : V := by
  rcases v with ⟨v, hv⟩
  cases v with
  | inl a => exact a
  | inr j =>
    have h : reinforcedColor (Sum.inr j : V ⊕ Fin n) = 0 := mem_partitionClass.mp hv
    exact (Fin.succ_ne_zero j h).elim

omit [DecidableEq V] in
@[simp] theorem inl_reinforcedBaseVertex
    (v : partitionClass (reinforcedColor (V := V) (n := n)) 0) :
    Sum.inl (reinforcedBaseVertex v) = v.val := by
  rcases v with ⟨v, hv⟩
  cases v with
  | inl a => rfl
  | inr j =>
    have h : reinforcedColor (Sum.inr j : V ⊕ Fin n) = 0 := mem_partitionClass.mp hv
    exact (Fin.succ_ne_zero j h).elim

def reinforcedBaseHom (H : RGraph r V) (hr : 2 ≤ r) :
    Hom ((reinforced H n).restrict (partitionClass reinforcedColor 0)) H where
  toFun := reinforcedBaseVertex
  map_edge := by
    intro e he
    have hm : ∀ v ∈ e.image Subtype.val, reinforcedColor v = 0 := by
      intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact mem_partitionClass.mp u.property
    obtain ⟨⟨a, ha, heq⟩, _⟩ := reinforced_mono_edge_internal (H := H) (n := n)
      hr (mem_restrict.mp he) hm
    have hi : (e.image reinforcedBaseVertex).image (Sum.inl : V → V ⊕ Fin n) =
        a.image Sum.inl := by
      rw [Finset.image_image, heq]
      congr 1
      funext v
      exact inl_reinforcedBaseVertex v
    have heq' := Finset.image_injective Sum.inl_injective hi
    rwa [heq']

theorem reinforced_otherClass_edgeless (H : RGraph r V) (hr : 2 ≤ r)
    {j : Fin (n + 1)} (hj : j ≠ 0) :
    ((reinforced H n).restrict (partitionClass reinforcedColor j)).edges = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  apply hj
  apply (reinforced_mono_edge_internal hr (mem_restrict.mp he) ?_).2
  intro v hv
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
  exact mem_partitionClass.mp u.property

end SingleSpectrum.RGraph
