/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.SingleRoot

/-! # Two copies of the three-edge configuration with different roots

This is the actual finite-hypergraph statement of Lemma 3.2.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All copies of `rootedJ` have the same distinguished root.  Since `rootedJ`
is two-covered, its homomorphisms are precisely injective copies. -/
def AllJRootsAt (H : RGraph 3 V) (a : V) : Prop :=
  ∀ f : Hom rootedJ H, f 0 = a

/-- A vertex deletion with the original ambient type retained. -/
def deleteVertex {r : ℕ} (H : RGraph r V) (a : V) : RGraph r V :=
  H.induce (Finset.univ.erase a)

@[simp] theorem mem_deleteVertex {r : ℕ} {H : RGraph r V} {a : V} {e : Finset V} :
    e ∈ (H.deleteVertex a).edges ↔ e ∈ H.edges ∧ a ∉ e := by
  simp [deleteVertex, Finset.subset_erase]

def deleteVertexHom {r : ℕ} (H : RGraph r V) (a : V) : Hom (H.deleteVertex a) H :=
  H.induceHom (Finset.univ.erase a)

omit [Fintype V] in
theorem mem_linkAt_iff_insert {r : ℕ} {H : RGraph (r + 1) V} {a : V} {e : Finset V} :
    e ∈ (H.linkAt a).edges ↔ a ∉ e ∧ insert a e ∈ H.edges := by
  constructor
  · intro h
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
    have ha := (Finset.mem_filter.mp hf).2
    exact ⟨Finset.notMem_erase _ _, by simpa [Finset.insert_erase ha] using
      (Finset.mem_filter.mp hf).1⟩
  · rintro ⟨ha, he⟩
    apply Finset.mem_image.mpr
    refine ⟨insert a e, Finset.mem_filter.mpr ⟨he, Finset.mem_insert_self _ _⟩, ?_⟩
    simp [ha]

/-- Three triples with a common root specify a genuine copy of `rootedJ`. -/
def rootedJHomOfTriples {H : RGraph 3 V} {a b c d : V}
    (h1 : H.tripleAdjacent a b c) (h2 : H.tripleAdjacent a b d)
    (h3 : H.tripleAdjacent a c d) : Hom rootedJ H where
  toFun := ![a, b, c, d]
  map_edge := by
    intro e he
    simp only [rootedJ, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simpa [tripleAdjacent] using h1
    · simpa [tripleAdjacent] using h2
    · simpa [tripleAdjacent] using h3

theorem AllJRootsAt.deleteVertex_noHom {H : RGraph 3 V} {a : V}
    (ha : H.AllJRootsAt a) : ¬ Nonempty (Hom rootedJ (H.deleteVertex a)) := by
  rintro ⟨f⟩
  have hroot : f 0 = a := ha ((H.deleteVertexHom a).comp f)
  have he := f.map_edge {0, 1, 2} (by decide)
  have hnot := (mem_deleteVertex.mp he).2
  apply hnot
  exact Finset.mem_image.mpr ⟨0, by simp, hroot⟩

theorem AllJRootsAt.link_delete_compatible {H : RGraph 3 V} {a : V}
    (ha : H.AllJRootsAt a) : PairTripleCompatible (H.linkAt a) (H.deleteVertex a) := by
  intro u v w he hp
  have heH := (mem_deleteVertex.mp he).1
  have hne : u ≠ a := by
    intro h
    subst u
    exact (mem_deleteVertex.mp he).2 (by simp)
  have huv := (mem_linkAt_iff_insert.mp hp.1).2
  have huw := (mem_linkAt_iff_insert.mp hp.2).2
  have h1 : H.tripleAdjacent u v a := by
    exact (H.tripleAdjacent_swap_right u a v).mp
      ((H.tripleAdjacent_swap_left a u v).mp huv)
  have h2 : H.tripleAdjacent u w a := by
    exact (H.tripleAdjacent_swap_right u a w).mp
      ((H.tripleAdjacent_swap_left a u w).mp huw)
  have hroot := ha (rootedJHomOfTriples heH h1 h2)
  exact hne hroot

/-- The root-deleted polynomial is the sum over edges avoiding the root. -/
theorem polynomial_deleteVertex {r : ℕ} (H : RGraph r V) (x : V → ℝ) (a : V) :
    (H.deleteVertex a).polynomial x = (r.factorial : ℝ) *
      ∑ e ∈ H.edges, if a ∉ e then ∏ v ∈ e, x v else 0 := by
  unfold polynomial deleteVertex induce
  simp [Finset.sum_filter, Finset.subset_erase]

/-- Exact separation of the contributions through and away from the root. -/
theorem polynomial_link_delete (H : RGraph 3 V) (x : V → ℝ) (a : V) :
    H.polynomial x = 3 * x a * (H.linkAt a).polynomial x +
      (H.deleteVertex a).polynomial x := by
  have hs : (∑ e ∈ H.edges, ∏ v ∈ e, x v) =
      (∑ e ∈ H.edges, if a ∈ e then ∏ v ∈ e, x v else 0) +
      (∑ e ∈ H.edges, if a ∉ e then ∏ v ∈ e, x v else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : a ∈ e <;> simp [he]
  have hl := H.mul_polynomial_linkAt x a
  norm_num at hl
  rw [H.polynomial_deleteVertex]
  change ((3 : ℕ).factorial : ℝ) * (∑ e ∈ H.edges, ∏ v ∈ e, x v) = _
  rw [hs]
  norm_num
  nlinarith only [hl]

/-- If every actual copy of `J` has the same root, the Lagrangian is at most
four ninths.  This proves the contrapositive estimate in Lemma 3.2. -/
theorem AllJRootsAt.lagrangian_le {H : RGraph 3 V} {a : V}
    (ha : H.AllJRootsAt a) : H.lagrangian ≤ 4 / 9 := by
  let : Nonempty V := ⟨a⟩
  apply H.lagrangian_le
  intro x hx
  rw [H.polynomial_link_delete x a]
  exact single_root_weighted_bound a
    (fun e he => H.linkAt_not_mem a he)
    (fun e he => (mem_deleteVertex.mp he).2)
    ha.deleteVertex_noHom ha.link_delete_compatible hx

/-- Lemma 3.2, as homomorphisms from the actual finite configuration. -/
theorem exists_rootedJ_homs_distinct_roots {H : RGraph 3 V}
    (hH : 4 / 9 < H.lagrangian) :
    ∃ f g : Hom rootedJ H, f 0 ≠ g 0 := by
  classical
  have hex : Nonempty (Hom rootedJ H) := by
    by_contra h
    have hb := lagrangian_le_third_of_no_rootedJ_hom h
    linarith
  obtain ⟨f⟩ := hex
  by_contra h
  push Not at h
  have ha : H.AllJRootsAt (f 0) := fun g => (h f g).symm
  have hb := ha.lagrangian_le
  linarith

/-- Lemma 3.2, with both witnesses explicitly given as injective copies. -/
theorem exists_rootedJ_embeddings_distinct_roots {H : RGraph 3 V}
    (hH : 4 / 9 < H.lagrangian) :
    ∃ f g : Embedding rootedJ H, f 0 ≠ g 0 := by
  obtain ⟨f, g, hfg⟩ := exists_rootedJ_homs_distinct_roots hH
  exact ⟨f.toEmbedding rootedJ_twoCovered, g.toEmbedding rootedJ_twoCovered, hfg⟩

end SingleSpectrum.RGraph
