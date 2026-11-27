/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.TriangleRemoval
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Exact finite counts for triangle removal

These are deterministic identities for the actual residual graph. The
drift identity is a double count over triangles and lost common neighbors;
its intersection correction is the single triangle on the three vertices.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem exists_third_of_card_three {t : Finset V} (ht : t.card = 3)
    {u v : V} (hu : u ∈ t) (hv : v ∈ t) (huv : u ≠ v) :
    ∃ w, w ≠ u ∧ w ≠ v ∧ t = {u, v, w} := by
  have hv' : v ∈ t.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hc : ((t.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, ht]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hwm : w ∈ (t.erase u).erase v := by rw [hw]; simp
  refine ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1,
    (Finset.mem_erase.mp hwm).1, ?_⟩
  calc
    t = insert u (t.erase u) := (Finset.insert_erase hu).symm
    _ = insert u (insert v ((t.erase u).erase v)) :=
      congrArg (insert u) (Finset.insert_erase hv').symm
    _ = {u, v, w} := by rw [hw]

variable [Fintype V]

def triangleExtensions (G : RGraph 2 V) (p : Finset V) : Finset (Finset V) :=
  G.triangles.edges.filter (fun t => p ⊆ t)

@[simp] theorem mem_triangleExtensions {G : RGraph 2 V} {p t : Finset V} :
    t ∈ G.triangleExtensions p ↔ t ∈ G.triangles.edges ∧ p ⊆ t :=
  Finset.mem_filter

def triangleDegree (G : RGraph 2 V) (p : Finset V) : ℕ :=
  (G.triangleExtensions p).card

theorem image_commonNeighbors_eq_triangleExtensions (G : RGraph 2 V) {u v : V}
    (huv : G.Adj u v) :
    (G.commonNeighbors u v).image (fun w => ({u, v, w} : Finset V)) =
      G.triangleExtensions {u, v} := by
  ext t
  constructor
  · intro ht
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
    exact mem_triangleExtensions.mpr
      ⟨(G.triple_mem_triangles_iff u v w).mpr ⟨huv, hw⟩,
        by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]⟩
  · intro ht
    obtain ⟨ht, hsub⟩ := mem_triangleExtensions.mp ht
    obtain ⟨w, _, _, heq⟩ := exists_third_of_card_three (u := u) (v := v) (G.triangles.uniform t ht)
      (hsub (by simp)) (hsub (by simp)) huv.ne
    have hw : w ∈ G.commonNeighbors u v :=
      ((G.triple_mem_triangles_iff u v w).mp (heq ▸ ht)).2
    exact Finset.mem_image.mpr ⟨w, hw, heq.symm⟩

theorem card_triangleExtensions_pair (G : RGraph 2 V) {u v : V} (huv : G.Adj u v) :
    (G.triangleExtensions {u, v}).card = G.commonNeighborCount u v := by
  rw [← G.image_commonNeighbors_eq_triangleExtensions huv]
  apply Finset.card_image_of_injOn
  intro a ha b _ hab
  have hau : a ≠ u := (mem_commonNeighbors.mp ha).1.ne.symm
  have hav : a ≠ v := (mem_commonNeighbors.mp ha).2.ne.symm
  change ({u, v, a} : Finset V) = {u, v, b} at hab
  have hm : a ∈ ({u, v, b} : Finset V) := by rw [← hab]; simp
  simpa [hau, hav] using hm

theorem triangleDegree_pair (G : RGraph 2 V) {u v : V} (huv : G.Adj u v) :
    G.triangleDegree {u, v} = G.commonNeighborCount u v :=
  G.card_triangleExtensions_pair huv

/-- Each actual triangle contributes its three residual pairs. -/
theorem three_mul_card_triangles (G : RGraph 2 V) :
    3 * G.triangles.edges.card = ∑ p ∈ G.edges, G.triangleDegree p := by
  symm
  calc
    _ = ∑ t ∈ G.triangles.edges, (G.edges.filter (fun p => p ⊆ t)).card := by
      simpa only [triangleDegree, triangleExtensions, Finset.bipartiteAbove,
        Finset.bipartiteBelow] using
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun p t : Finset V => p ⊆ t) (s := G.edges) (t := G.triangles.edges)
    _ = ∑ _t ∈ G.triangles.edges, 3 := by
      apply Finset.sum_congr rfl
      intro t ht
      have heq : G.edges.filter (fun p => p ⊆ t) = t.powersetCard 2 := by
        ext p
        constructor
        · intro hp
          obtain ⟨hp, hpt⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_powersetCard.mpr ⟨hpt, G.uniform p hp⟩
        · intro hp
          exact Finset.mem_filter.mpr
            ⟨(mem_triangles.mp ht).2 hp, (Finset.mem_powersetCard.mp hp).1⟩
      simp [heq, Finset.card_powersetCard, G.triangles.uniform t ht]
    _ = _ := by simp [Nat.mul_comm]

theorem three_mul_card_triangles_real (G : RGraph 2 V) :
    3 * (G.triangles.edges.card : ℝ) = ∑ p ∈ G.edges, (G.triangleDegree p : ℝ) := by
  exact_mod_cast G.three_mul_card_triangles

theorem card_triangles_lower_of_commonNeighborCount (G : RGraph 2 V) {L : ℝ}
    (hY : ∀ u v, u ≠ v → L ≤ (G.commonNeighborCount u v : ℝ)) :
    (G.edges.card : ℝ) * L ≤ 3 * (G.triangles.edges.card : ℝ) := by
  rw [G.three_mul_card_triangles_real]
  calc
    _ = ∑ _p ∈ G.edges, L := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (G.uniform p hp)
      rw [G.triangleDegree_pair hp]
      exact hY u v huv

theorem card_triangles_upper_of_commonNeighborCount (G : RGraph 2 V) {U : ℝ}
    (hY : ∀ u v, u ≠ v → (G.commonNeighborCount u v : ℝ) ≤ U) :
    3 * (G.triangles.edges.card : ℝ) ≤ (G.edges.card : ℝ) * U := by
  rw [G.three_mul_card_triangles_real]
  calc
    _ ≤ ∑ _p ∈ G.edges, U := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (G.uniform p hp)
      rw [G.triangleDegree_pair hp]
      exact hY u v huv
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem triangleExtensions_inter_card (G : RGraph 2 V) {u v w : V}
    (huv : u ≠ v) (hw : w ∈ G.commonNeighbors u v) :
    (G.triangleExtensions {u, w} ∩ G.triangleExtensions {v, w}).card =
      if G.Adj u v then 1 else 0 := by
  by_cases hadj : G.Adj u v
  · have htri := (G.triple_mem_triangles_iff u v w).mpr ⟨hadj, hw⟩
    have heq : G.triangleExtensions {u, w} ∩ G.triangleExtensions {v, w} =
        {{u, v, w}} := by
      ext t
      constructor
      · intro ht
        obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ht
        obtain ⟨ha, hsuba⟩ := mem_triangleExtensions.mp ha
        obtain ⟨_, hsubb⟩ := mem_triangleExtensions.mp hb
        have hs : ({u, v, w} : Finset V) ⊆ t := by
          simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨hsuba (by simp), hsubb (by simp), hsuba (by simp)⟩
        have htq : ({u, v, w} : Finset V) = t :=
          Finset.eq_of_subset_of_card_le hs
            (by rw [G.triangles.uniform t ha, G.triangles.uniform _ htri])
        exact Finset.mem_singleton.mpr htq.symm
      · intro ht
        obtain rfl := Finset.mem_singleton.mp ht
        apply Finset.mem_inter.mpr
        constructor <;> apply mem_triangleExtensions.mpr
        · exact ⟨htri, by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]⟩
        · exact ⟨htri, by simp⟩
    simp only [heq, Finset.card_singleton, hadj, ite_true]
  · have heq : G.triangleExtensions {u, w} ∩ G.triangleExtensions {v, w} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ht
      obtain ⟨ha, hsuba⟩ := mem_triangleExtensions.mp ha
      obtain ⟨_, hsubb⟩ := mem_triangleExtensions.mp hb
      exact hadj (G.adj_of_mem_triangles ha (hsuba (by simp)) (hsubb (by simp)) huv)
    simp only [heq, Finset.card_empty, hadj, ite_false]

theorem triangleExtensions_union_card_real (G : RGraph 2 V) {u v w : V}
    (huv : u ≠ v) (hw : w ∈ G.commonNeighbors u v) :
    ((G.triangleExtensions {u, w} ∪ G.triangleExtensions {v, w}).card : ℝ) =
      (G.commonNeighborCount u w : ℝ) + G.commonNeighborCount v w -
        if G.Adj u v then 1 else 0 := by
  have hc : ((G.triangleExtensions {u, w} ∪ G.triangleExtensions {v, w}).card : ℝ) +
      (G.triangleExtensions {u, w} ∩ G.triangleExtensions {v, w}).card =
      (G.triangleExtensions {u, w}).card + (G.triangleExtensions {v, w}).card := by
    exact_mod_cast Finset.card_union_add_card_inter
      (G.triangleExtensions {u, w}) (G.triangleExtensions {v, w})
  rw [G.triangleExtensions_inter_card huv hw,
    G.card_triangleExtensions_pair (mem_commonNeighbors.mp hw).1,
    G.card_triangleExtensions_pair (mem_commonNeighbors.mp hw).2] at hc
  split_ifs at hc ⊢ <;> norm_num at hc ⊢ <;> linarith

/-- The exact unnormalized conditional drift, including the overlap
correction for the triangle on `u`, `v`, and the common neighbor. -/
theorem sum_commonNeighborCount_drop (G : RGraph 2 V) {u v : V} (huv : u ≠ v) :
    (∑ t ∈ G.triangles.edges,
      ((G.commonNeighborCount u v : ℝ) - (G.removeTriangle t).commonNeighborCount u v)) =
      ∑ w ∈ G.commonNeighbors u v,
        ((G.commonNeighborCount u w : ℝ) + G.commonNeighborCount v w -
          if G.Adj u v then 1 else 0) := by
  have hfilter (w : V) :
      G.triangles.edges.filter (fun t => w ∈ t ∧ (u ∈ t ∨ v ∈ t)) =
        G.triangleExtensions {u, w} ∪ G.triangleExtensions {v, w} := by
    ext t
    simp only [triangleExtensions, Finset.mem_filter, Finset.mem_union,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]
    tauto
  have hsum : (∑ t ∈ G.triangles.edges, (G.lostCommonNeighbors t u v).card) =
      ∑ w ∈ G.commonNeighbors u v,
        (G.triangleExtensions {u, w} ∪ G.triangleExtensions {v, w}).card := by
    simpa only [lostCommonNeighbors, Finset.bipartiteAbove, Finset.bipartiteBelow, hfilter] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun t w => w ∈ t ∧ (u ∈ t ∨ v ∈ t))
        (s := G.triangles.edges) (t := G.commonNeighbors u v)
  have hsumR : (∑ t ∈ G.triangles.edges, ((G.lostCommonNeighbors t u v).card : ℝ)) =
      ∑ w ∈ G.commonNeighbors u v,
        ((G.triangleExtensions {u, w} ∪ G.triangleExtensions {v, w}).card : ℝ) := by
    exact_mod_cast hsum
  calc
    _ = ∑ t ∈ G.triangles.edges, ((G.lostCommonNeighbors t u v).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro t _
      have h : ((G.removeTriangle t).commonNeighborCount u v : ℝ) +
          (G.lostCommonNeighbors t u v).card = G.commonNeighborCount u v := by
        exact_mod_cast G.commonNeighborCount_remove_add_lost t u v
      linarith
    _ = _ := hsumR
    _ = _ := Finset.sum_congr rfl (fun w hw => G.triangleExtensions_union_card_real huv hw)

theorem card_triangles_containing_le_choose (G : RGraph 2 V) (u : V) :
    (G.triangles.edges.filter (fun t => u ∈ t)).card ≤ (Fintype.card V).choose 2 := by
  have hinj : Set.InjOn (fun t : Finset V => t.erase u)
      (G.triangles.edges.filter (fun t => u ∈ t)) := by
    intro t ht t' ht' h
    exact erase_injOn_containing u (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp ht').2 h
  have hc : (G.triangles.linkAt u).edges.card ≤ (Fintype.card V).choose 2 := by
    calc
      _ ≤ (complete : RGraph 2 V).edges.card :=
        Finset.card_le_card (G.triangles.linkAt u).edges_subset_complete
      _ = _ := card_complete_edges
  change ((G.triangles.edges.filter (fun t => u ∈ t)).image (fun t => t.erase u)).card ≤
    (Fintype.card V).choose 2 at hc
  rwa [Finset.card_image_of_injOn hinj] at hc

def affectedTriangles (G : RGraph 2 V) (u v : V) : Finset (Finset V) :=
  G.triangles.edges.filter (fun t =>
    (G.removeTriangle t).commonNeighborCount u v ≠ G.commonNeighborCount u v)

/-- Only triangles containing at least one tracked endpoint can change its
common-neighbor count, so at most `N²` choices can change it. -/
theorem affectedTriangles_card_le_sq (G : RGraph 2 V) (u v : V) :
    (G.affectedTriangles u v).card ≤ (Fintype.card V) ^ 2 := by
  have hsub : G.affectedTriangles u v ⊆
      G.triangles.edges.filter (fun t => u ∈ t) ∪
        G.triangles.edges.filter (fun t => v ∈ t) := by
    intro t ht
    obtain ⟨ht, hchange⟩ := Finset.mem_filter.mp ht
    by_cases hu : u ∈ t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hu⟩)
    · by_cases hv : v ∈ t
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hv⟩)
      · apply False.elim
        apply hchange
        exact congrArg Finset.card (G.commonNeighbors_removeTriangle_of_not_mem hu hv)
  calc
    _ ≤ (G.triangles.edges.filter (fun t => u ∈ t) ∪
        G.triangles.edges.filter (fun t => v ∈ t)).card := Finset.card_le_card hsub
    _ ≤ (G.triangles.edges.filter (fun t => u ∈ t)).card +
        (G.triangles.edges.filter (fun t => v ∈ t)).card := Finset.card_union_le _ _
    _ ≤ 2 * (Fintype.card V).choose 2 := by
      have hu := G.card_triangles_containing_le_choose u
      have hv := G.card_triangles_containing_le_choose v
      omega
    _ ≤ (Fintype.card V) ^ 2 := by
      have h : (2 : ℝ) * ((Fintype.card V).choose 2 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        rw [Nat.cast_choose_two]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
      exact_mod_cast h

/-- The unnormalized second moment needed by the finite-process
concentration argument. -/
theorem sum_sq_commonNeighborCount_increment_le (G : RGraph 2 V) (u v : V) :
    (∑ t ∈ G.triangles.edges,
      (((G.removeTriangle t).commonNeighborCount u v : ℝ) -
        G.commonNeighborCount u v) ^ 2) ≤ 4 * (Fintype.card V : ℝ) ^ 2 := by
  let d : Finset V → ℝ := fun t =>
    ((G.removeTriangle t).commonNeighborCount u v : ℝ) - G.commonNeighborCount u v
  have hbound (t : Finset V) (ht : t ∈ G.triangles.edges) :
      (d t) ^ 2 ≤ if (G.removeTriangle t).commonNeighborCount u v ≠
        G.commonNeighborCount u v then 4 else 0 := by
    by_cases heq : (G.removeTriangle t).commonNeighborCount u v = G.commonNeighborCount u v
    · simp [heq, d]
    · rw [ite_eq_left heq]
      have h := G.commonNeighborCount_remove_sub_bounds ht u v
      have hlo : -2 ≤ d t := h.1
      have hhi : d t ≤ 0 := h.2
      have hp := mul_nonneg (show 0 ≤ d t + 2 by linarith)
        (show 0 ≤ 2 - d t by linarith)
      nlinarith
  calc
    _ ≤ ∑ t ∈ G.triangles.edges,
        if (G.removeTriangle t).commonNeighborCount u v ≠ G.commonNeighborCount u v
          then (4 : ℝ) else 0 := Finset.sum_le_sum hbound
    _ = 4 * (G.affectedTriangles u v).card := by
      rw [← Finset.sum_filter]
      change (∑ _t ∈ G.affectedTriangles u v, (4 : ℝ)) = _
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      have hc : ((G.affectedTriangles u v).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
        exact_mod_cast G.affectedTriangles_card_le_sq u v
      linarith

end SingleSpectrum.RGraph
