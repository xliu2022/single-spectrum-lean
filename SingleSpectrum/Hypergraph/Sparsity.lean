/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic

/-! # Sparse triple systems

Sparsity means that every set of at least two vertices spans at most its
cardinality minus two edges. Codegree counts edges containing a fixed pair.
Both conditions are inherited by subgraphs and by restriction of the vertex type.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The number of edges containing a given pair of vertices. -/
def codegree (H : RGraph 3 V) (u v : V) : ℕ :=
  (H.edges.filter (fun e => u ∈ e ∧ v ∈ e)).card

/-- An upper bound on all codegrees of distinct vertex pairs. -/
def CodegreeLe (H : RGraph 3 V) (k : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → H.codegree u v ≤ k

/-- Every induced subgraph on at least two vertices has at most `v - 2` edges. -/
def Sparse (H : RGraph 3 V) : Prop :=
  ∀ s : Finset V, 2 ≤ s.card → (H.induce s).edges.card ≤ s.card - 2

/-- Codegree at most two and sparsity on every set of at most `m` vertices. -/
def LocallyAdmissible (H : RGraph 3 V) (m : ℕ) : Prop :=
  H.CodegreeLe 2 ∧
    ∀ s : Finset V, 2 ≤ s.card → s.card ≤ m →
      (H.induce s).edges.card ≤ s.card - 2

theorem LocallyAdmissible.of_le {H : RGraph 3 V} {m n : ℕ}
    (hH : H.LocallyAdmissible m) (hnm : n ≤ m) : H.LocallyAdmissible n :=
  ⟨hH.1, fun s hs hsn => hH.2 s hs (hsn.trans hnm)⟩

theorem codegree_mono {H K : RGraph 3 V} (hHK : H.edges ⊆ K.edges) (u v : V) :
    H.codegree u v ≤ K.codegree u v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hHK)

theorem CodegreeLe.mono {H K : RGraph 3 V} {k : ℕ}
    (hK : K.CodegreeLe k) (hHK : H.edges ⊆ K.edges) : H.CodegreeLe k := by
  intro u v huv
  exact (codegree_mono hHK u v).trans (hK huv)

theorem Sparse.mono {H K : RGraph 3 V}
    (hK : K.Sparse) (hHK : H.edges ⊆ K.edges) : H.Sparse := by
  intro s hs
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hHK)).trans (hK s hs)

theorem LocallyAdmissible.mono {H K : RGraph 3 V} {m : ℕ}
    (hK : K.LocallyAdmissible m) (hHK : H.edges ⊆ K.edges) :
    H.LocallyAdmissible m := by
  refine ⟨hK.1.mono hHK, ?_⟩
  intro s hs hsm
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hHK)).trans (hK.2 s hs hsm)

theorem card_induce_restrict_le (H : RGraph 3 V) (s : Finset V) (t : Finset s) :
    ((H.restrict s).induce t).edges.card ≤
      (H.induce (t.image Subtype.val)).edges.card := by
  apply Finset.card_le_card_of_injOn (fun e => e.image Subtype.val)
  · intro e he
    obtain ⟨he, het⟩ := mem_induce.mp he
    exact mem_induce.mpr ⟨mem_restrict.mp he, Finset.image_subset_image het⟩
  · exact (Finset.image_injective Subtype.val_injective).injOn

theorem Sparse.restrict {H : RGraph 3 V} (hH : H.Sparse) (s : Finset V) :
    (H.restrict s).Sparse := by
  intro t ht
  have hcard : (t.image Subtype.val).card = t.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have h := hH (t.image Subtype.val) (by simpa [hcard] using ht)
  exact (card_induce_restrict_le H s t).trans (by simpa [hcard] using h)

theorem codegree_restrict_le (H : RGraph 3 V) (s : Finset V) (u v : s) :
    (H.restrict s).codegree u v ≤ H.codegree u.val v.val := by
  apply Finset.card_le_card_of_injOn (fun e => e.image Subtype.val)
  · intro e he
    obtain ⟨he, hu, hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨mem_restrict.mp he,
      Finset.mem_image.mpr ⟨u, hu, rfl⟩, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  · exact (Finset.image_injective Subtype.val_injective).injOn

theorem CodegreeLe.restrict {H : RGraph 3 V} {k : ℕ}
    (hH : H.CodegreeLe k) (s : Finset V) : (H.restrict s).CodegreeLe k := by
  intro u v huv
  exact (codegree_restrict_le H s u v).trans (hH (fun h => huv (Subtype.ext h)))

theorem LocallyAdmissible.restrict {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) (s : Finset V) :
    (H.restrict s).LocallyAdmissible m := by
  refine ⟨hH.1.restrict s, ?_⟩
  intro t ht htm
  have hcard : (t.image Subtype.val).card = t.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have h := hH.2 (t.image Subtype.val) (by simpa [hcard] using ht)
    (by simpa [hcard] using htm)
  exact (card_induce_restrict_le H s t).trans (by simpa [hcard] using h)

theorem LocallyAdmissible.sparse_restrict {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) {s : Finset V} (hs : s.card ≤ m) :
    (H.restrict s).Sparse := by
  intro t ht
  apply (hH.restrict s).2 t ht
  exact (Finset.card_le_univ t).trans (by simpa using hs)

theorem Sparse.locallyAdmissible {H : RGraph 3 V} (hH : H.Sparse)
    (hcodeg : H.CodegreeLe 2) (m : ℕ) : H.LocallyAdmissible m :=
  ⟨hcodeg, fun s hs _ => hH s hs⟩

variable [Fintype V]

theorem Sparse.card_edges_le {H : RGraph 3 V} (hH : H.Sparse)
    (hV : 2 ≤ Fintype.card V) : H.edges.card ≤ Fintype.card V - 2 := by
  simpa [induce] using hH Finset.univ (by simpa using hV)

/-- Counting the pairs covered by the edges of a two-covered triple system. -/
theorem TwoCovered.choose_two_le_three_mul_edges {H : RGraph 3 V} (hH : H.TwoCovered) :
    (Fintype.card V).choose 2 ≤ 3 * H.edges.card := by
  have hsub : Finset.univ.powersetCard 2 ⊆ H.edges.biUnion (fun e => e.powersetCard 2) := by
    intro p hp
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    obtain ⟨e, he, hu, hv⟩ := hH huv
    apply Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
    exact Finset.mem_powersetCard.mpr
      ⟨by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hu hv, by simp [huv]⟩
  calc
    (Fintype.card V).choose 2 = (Finset.univ.powersetCard 2 : Finset (Finset V)).card :=
      by simp
    _ ≤ (H.edges.biUnion (fun e => e.powersetCard 2)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ H.edges, (e.powersetCard 2).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ H.edges, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [Finset.card_powersetCard, H.uniform e he]
    _ = 3 * H.edges.card := by simp [Nat.mul_comm]

omit [Fintype V] in
/-- With at most two edges, two-coverage forces every vertex into each edge. -/
theorem TwoCovered.mem_edge_of_card_edges_le_two {H : RGraph 3 V}
    (hH : H.TwoCovered) (hE : H.edges.card ≤ 2) {e : Finset V} (he : e ∈ H.edges)
    (v : V) : v ∈ e := by
  by_contra hve
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [H.uniform e he]; omega)
  obtain ⟨f, hf, hvf, huf⟩ := hH (show v ≠ u by rintro rfl; exact hve hu)
  have hef : e ≠ f := by rintro rfl; exact hve hvf
  have hnot : ¬ e ⊆ f := by
    intro hsub
    exact hef (Finset.eq_of_subset_of_card_le hsub (by rw [H.uniform e he, H.uniform f hf]))
  obtain ⟨w, hwe, hwf⟩ := Finset.not_subset.mp hnot
  obtain ⟨g, hg, hvg, hwg⟩ := hH (show v ≠ w by rintro rfl; exact hve hwe)
  have heg : e ≠ g := by rintro rfl; exact hve hvg
  have hfg : f ≠ g := by rintro rfl; exact hwf hwg
  have hthree : ({e, f, g} : Finset (Finset V)) ⊆ H.edges := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨he, hf, hg⟩
  have hcard := Finset.card_le_card hthree
  simp [hef, heg, hfg] at hcard
  omega

/-- A nonempty sparse two-covered triple system has exactly three vertices. -/
theorem Sparse.card_eq_three_of_twoCovered {H : RGraph 3 V} (hS : H.Sparse)
    (hT : H.TwoCovered) (hE : H.edges.Nonempty) : Fintype.card V = 3 := by
  obtain ⟨e, he⟩ := hE
  have hN : 3 ≤ Fintype.card V := by
    calc
      3 = e.card := (H.uniform e he).symm
      _ ≤ Fintype.card V := Finset.card_le_univ e
  have hcard := hS.card_edges_le (by omega)
  have hpairs := hT.choose_two_le_three_mul_edges
  have hchoose : (Fintype.card V).choose 2 ≤ 3 * (Fintype.card V - 2) :=
    hpairs.trans (Nat.mul_le_mul_left _ hcard)
  have hreal : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ≤
      3 * ((Fintype.card V : ℝ) - 2) := by
    have hc : ((Fintype.card V).choose 2 : ℝ) ≤ 3 * ((Fintype.card V - 2 : ℕ) : ℝ) :=
      by exact_mod_cast hchoose
    rw [Nat.cast_choose_two, Nat.cast_sub (show 2 ≤ Fintype.card V by omega)] at hc
    norm_num at hc ⊢
    exact hc
  have hN4 : Fintype.card V ≤ 4 := by
    by_contra hn
    have hn5 : (5 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 5 ≤ Fintype.card V by omega)
    nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 5)]
  have hE2 : H.edges.card ≤ 2 := by omega
  have huniv : (Finset.univ : Finset V) ⊆ e := by
    intro v _
    exact hT.mem_edge_of_card_edges_le_two hE2 he v
  have hN3 := Finset.card_le_card huniv
  simp only [Finset.card_univ, H.uniform e he] at hN3
  exact Nat.le_antisymm hN3 hN

end SingleSpectrum.RGraph
