/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.TrianglePacking

/-! # Actual triangle removal and its one-step invariants

Residual ordinary graphs are two-uniform hypergraphs. Their available
triangles form a three-uniform hypergraph, and removing a triangle deletes
its three pairs. Common-neighbor counts are tracked for every distinct
vertex pair, including pairs which are not residual edges.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def Adj (G : RGraph 2 V) (u v : V) : Prop := {u, v} ∈ G.edges

instance (G : RGraph 2 V) (u v : V) : Decidable (G.Adj u v) :=
  inferInstanceAs (Decidable ({u, v} ∈ G.edges))

theorem Adj.ne {G : RGraph 2 V} {u v : V} (h : G.Adj u v) : u ≠ v :=
  Finset.card_pair_eq_two_iff.mp (G.uniform _ h)

theorem Adj.symm {G : RGraph 2 V} {u v : V} (h : G.Adj u v) : G.Adj v u := by
  simpa only [Adj, Finset.pair_comm] using h

theorem adj_comm (G : RGraph 2 V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨Adj.symm, Adj.symm⟩

@[simp] theorem not_adj_self (G : RGraph 2 V) (u : V) : ¬ G.Adj u u :=
  fun h => h.ne rfl

/-- Delete all pairs of the specified triple. This is defined for every
finite set; the transition lemmas require that it is an actual triangle. -/
def removeTriangle (G : RGraph 2 V) (t : Finset V) : RGraph 2 V where
  edges := G.edges \ t.powersetCard 2
  uniform := fun p hp => G.uniform p (Finset.mem_sdiff.mp hp).1

@[simp] theorem mem_removeTriangle {G : RGraph 2 V} {t p : Finset V} :
    p ∈ (G.removeTriangle t).edges ↔ p ∈ G.edges ∧ p ∉ t.powersetCard 2 :=
  Finset.mem_sdiff

theorem adj_removeTriangle (G : RGraph 2 V) (t : Finset V) (u v : V) :
    (G.removeTriangle t).Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ t ∧ v ∈ t) := by
  change ({u, v} ∈ G.edges \ t.powersetCard 2) ↔ _
  constructor
  · intro h
    obtain ⟨hG, hdel⟩ := Finset.mem_sdiff.mp h
    refine ⟨hG, fun hmem => hdel (Finset.mem_powersetCard.mpr ⟨?_, G.uniform _ hG⟩)⟩
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hmem
  · rintro ⟨hG, hnot⟩
    refine Finset.mem_sdiff.mpr ⟨hG, fun hdel => hnot ?_⟩
    have hs := (Finset.mem_powersetCard.mp hdel).1
    exact ⟨hs (by simp), hs (by simp)⟩

variable [Fintype V]

def triangles (G : RGraph 2 V) : RGraph 3 V where
  edges := (complete : RGraph 3 V).edges.filter (fun t => t.powersetCard 2 ⊆ G.edges)
  uniform := fun _ ht => mem_complete.mp (Finset.mem_filter.mp ht).1

@[simp] theorem mem_triangles {G : RGraph 2 V} {t : Finset V} :
    t ∈ G.triangles.edges ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ G.edges := by
  simp only [triangles, Finset.mem_filter, mem_complete]

theorem adj_of_mem_triangles (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) {u v : V} (hu : u ∈ t) (hv : v ∈ t)
    (huv : u ≠ v) : G.Adj u v := by
  apply (mem_triangles.mp ht).2
  apply Finset.mem_powersetCard.mpr
  exact ⟨by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro hu hv, by simp [huv]⟩

def commonNeighbors (G : RGraph 2 V) (u v : V) : Finset V :=
  Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)

@[simp] theorem mem_commonNeighbors {G : RGraph 2 V} {u v w : V} :
    w ∈ G.commonNeighbors u v ↔ G.Adj u w ∧ G.Adj v w := by
  simp only [commonNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

def commonNeighborCount (G : RGraph 2 V) (u v : V) : ℕ :=
  (G.commonNeighbors u v).card

theorem commonNeighbors_comm (G : RGraph 2 V) (u v : V) :
    G.commonNeighbors u v = G.commonNeighbors v u := by
  ext w
  simp only [mem_commonNeighbors, and_comm]

theorem commonNeighborCount_comm (G : RGraph 2 V) (u v : V) :
    G.commonNeighborCount u v = G.commonNeighborCount v u :=
  congrArg Finset.card (G.commonNeighbors_comm u v)

@[simp] theorem left_not_mem_commonNeighbors (G : RGraph 2 V) (u v : V) :
    u ∉ G.commonNeighbors u v := by simp

@[simp] theorem right_not_mem_commonNeighbors (G : RGraph 2 V) (u v : V) :
    v ∉ G.commonNeighbors u v := by simp

theorem commonNeighborCount_le_card (G : RGraph 2 V) (u v : V) :
    G.commonNeighborCount u v ≤ Fintype.card V := Finset.card_le_univ _

@[simp] theorem complete_adj (u v : V) : (complete : RGraph 2 V).Adj u v ↔ u ≠ v := by
  simp only [Adj, mem_complete, Finset.card_pair_eq_two_iff]

theorem commonNeighbors_complete (u v : V) :
    (complete : RGraph 2 V).commonNeighbors u v = Finset.univ \ {u, v} := by
  ext w
  simp only [mem_commonNeighbors, complete_adj, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
  exact ⟨fun h => ⟨Ne.symm h.1, Ne.symm h.2⟩, fun h => ⟨Ne.symm h.1, Ne.symm h.2⟩⟩

theorem commonNeighborCount_complete {u v : V} (huv : u ≠ v) :
    (complete : RGraph 2 V).commonNeighborCount u v = Fintype.card V - 2 := by
  unfold commonNeighborCount
  rw [commonNeighbors_complete,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]

@[simp] theorem triangles_complete : (complete : RGraph 2 V).triangles = complete := by
  ext t
  rw [mem_triangles, mem_complete]
  exact ⟨And.left, fun ht => ⟨ht,
    fun p hp => mem_complete.mpr (Finset.mem_powersetCard.mp hp).2⟩⟩

theorem triple_mem_triangles_iff (G : RGraph 2 V) (u v w : V) :
    {u, v, w} ∈ G.triangles.edges ↔ G.Adj u v ∧ w ∈ G.commonNeighbors u v := by
  constructor
  · intro ht
    have hd := Finset.card_triple_eq_three_iff.mp (G.triangles.uniform _ ht)
    exact ⟨G.adj_of_mem_triangles ht (by simp) (by simp) hd.1,
      mem_commonNeighbors.mpr
        ⟨G.adj_of_mem_triangles ht (by simp) (by simp) hd.2.1,
          G.adj_of_mem_triangles ht (by simp) (by simp) hd.2.2⟩⟩
  · rintro ⟨huv, hw⟩
    obtain ⟨huw, hvw⟩ := mem_commonNeighbors.mp hw
    refine mem_triangles.mpr ⟨Finset.card_triple_eq_three_iff.mpr
      ⟨huv.ne, huw.ne, hvw.ne⟩, ?_⟩
    intro p hp
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have ha := hsub (by simp : a ∈ ({a, b} : Finset V))
    have hb := hsub (by simp : b ∈ ({a, b} : Finset V))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact False.elim (hab rfl)
      | exact huv
      | exact huw
      | exact hvw
      | exact huv.symm
      | exact huw.symm
      | exact hvw.symm

/-- Exactly the old common neighbors which disappear at this step. -/
def lostCommonNeighbors (G : RGraph 2 V) (t : Finset V) (u v : V) : Finset V :=
  (G.commonNeighbors u v).filter (fun w => w ∈ t ∧ (u ∈ t ∨ v ∈ t))

theorem commonNeighbors_removeTriangle (G : RGraph 2 V) (t : Finset V) (u v : V) :
    (G.removeTriangle t).commonNeighbors u v =
      (G.commonNeighbors u v).filter (fun w => ¬ (w ∈ t ∧ (u ∈ t ∨ v ∈ t))) := by
  ext w
  simp only [mem_commonNeighbors, Finset.mem_filter, adj_removeTriangle]
  tauto

theorem commonNeighbors_removeTriangle_of_not_mem (G : RGraph 2 V) {t : Finset V}
    {u v : V} (hu : u ∉ t) (hv : v ∉ t) :
    (G.removeTriangle t).commonNeighbors u v = G.commonNeighbors u v := by
  simp [commonNeighbors_removeTriangle, hu, hv]

theorem commonNeighborCount_remove_add_lost (G : RGraph 2 V) (t : Finset V)
    (u v : V) :
    (G.removeTriangle t).commonNeighborCount u v + (G.lostCommonNeighbors t u v).card =
      G.commonNeighborCount u v := by
  unfold commonNeighborCount lostCommonNeighbors
  rw [commonNeighbors_removeTriangle]
  have h := Finset.card_filter_add_card_filter_not (s := G.commonNeighbors u v)
    (fun w => w ∈ t ∧ (u ∈ t ∨ v ∈ t))
  omega

theorem commonNeighborCount_remove_le (G : RGraph 2 V) (t : Finset V) (u v : V) :
    (G.removeTriangle t).commonNeighborCount u v ≤ G.commonNeighborCount u v := by
  have h := G.commonNeighborCount_remove_add_lost t u v
  omega

theorem lostCommonNeighbors_card_le_two (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) (u v : V) :
    (G.lostCommonNeighbors t u v).card ≤ 2 := by
  have hbound (z : V) (hz : z ∈ t) (hzn : z ∉ G.commonNeighbors u v) :
      (G.lostCommonNeighbors t u v).card ≤ 2 := by
    have hs : G.lostCommonNeighbors t u v ⊆ t.erase z := by
      intro w hw
      obtain ⟨hwn, hwt, _⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_erase.mpr ⟨fun h => hzn (h ▸ hwn), hwt⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hz, G.triangles.uniform t ht] at hc
    exact hc
  by_cases hu : u ∈ t
  · exact hbound u hu (G.left_not_mem_commonNeighbors u v)
  · by_cases hv : v ∈ t
    · exact hbound v hv (G.right_not_mem_commonNeighbors u v)
    · simp [lostCommonNeighbors, hu, hv]

theorem commonNeighborCount_sub_remove_le_two (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) (u v : V) :
    G.commonNeighborCount u v - (G.removeTriangle t).commonNeighborCount u v ≤ 2 := by
  have h := G.commonNeighborCount_remove_add_lost t u v
  have htwo := G.lostCommonNeighbors_card_le_two ht u v
  omega

theorem commonNeighborCount_remove_sub_bounds (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) (u v : V) :
    -2 ≤ ((G.removeTriangle t).commonNeighborCount u v : ℝ) - G.commonNeighborCount u v ∧
      ((G.removeTriangle t).commonNeighborCount u v : ℝ) - G.commonNeighborCount u v ≤ 0 := by
  have h : ((G.removeTriangle t).commonNeighborCount u v : ℝ) +
      (G.lostCommonNeighbors t u v).card = G.commonNeighborCount u v := by
    exact_mod_cast G.commonNeighborCount_remove_add_lost t u v
  have htwo : ((G.lostCommonNeighbors t u v).card : ℝ) ≤ 2 := by
    exact_mod_cast G.lostCommonNeighbors_card_le_two ht u v
  have hn := Nat.cast_nonneg (α := ℝ) (G.lostCommonNeighbors t u v).card
  constructor <;> linarith

theorem commonNeighborCount_remove_abs_sub_le_two (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) (u v : V) :
    |((G.removeTriangle t).commonNeighborCount u v : ℝ) - G.commonNeighborCount u v| ≤ 2 := by
  have h := G.commonNeighborCount_remove_sub_bounds ht u v
  exact abs_le.mpr ⟨h.1, h.2.trans (by norm_num)⟩

theorem removeTriangle_edges_card (G : RGraph 2 V) {t : Finset V}
    (ht : t ∈ G.triangles.edges) : (G.removeTriangle t).edges.card + 3 = G.edges.card := by
  have htri := mem_triangles.mp ht
  have hc := Finset.card_sdiff_add_card_eq_card htri.2
  simpa [removeTriangle, Finset.card_powersetCard, htri.1] using hc

theorem availableTriples_eq_triangles_unusedPairs (P : RGraph 3 V) :
    P.availableTriples = P.unusedPairs.triangles := by
  ext t
  rw [mem_availableTriples, mem_triangles]
  exact availableTriple_iff_unusedPairs P t

@[simp] theorem mem_triangles_unusedPairs {P : RGraph 3 V} {t : Finset V} :
    t ∈ P.unusedPairs.triangles.edges ↔ P.AvailableTriple t := by
  rw [← P.availableTriples_eq_triangles_unusedPairs, mem_availableTriples]

theorem unusedPairs_insertAvailableTriple (P : RGraph 3 V) (t : Finset V)
    (ht : P.AvailableTriple t) :
    (P.insertAvailableTriple t ht).unusedPairs = P.unusedPairs.removeTriangle t := by
  ext p
  simp only [unusedPairs, removeTriangle, coveredPairs_insertAvailableTriple,
    Finset.mem_sdiff, Finset.mem_union]
  tauto

@[simp] theorem unusedPairs_empty : (empty : RGraph 3 V).unusedPairs = complete := by
  ext p
  simp [unusedPairs, coveredPairs]

@[simp] theorem availableTriples_empty : (empty : RGraph 3 V).availableTriples = complete := by
  rw [availableTriples_eq_triangles_unusedPairs, unusedPairs_empty, triangles_complete]

end SingleSpectrum.RGraph
