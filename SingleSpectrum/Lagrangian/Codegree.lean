/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Sparse
public import SingleSpectrum.Analysis.SymmetricSums
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Weighted link estimates from bounded codegree

The sum of the weighted vertex links is a sum over pair incidences in edges.
Two applications of the finite Cauchy--Schwarz inequality and codegree at most
two give the squared estimate used in the sparse-cone argument.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem sum_erase_eq_sum_pairs {e : Finset V} (he : e.card = 3)
    (F : Finset V → ℝ) :
    (∑ v ∈ e, F (e.erase v)) = ∑ p ∈ e.powersetCard 2, F p := by
  apply Finset.sum_bij (fun v _ => e.erase v)
  · intro v hv
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset _ _, by simp [Finset.card_erase_of_mem hv, he]⟩
  · intro u hu v hv h
    exact e.erase_injOn hu hv h
  · intro p hp
    obtain ⟨hpe, hpc⟩ := Finset.mem_powersetCard.mp hp
    obtain ⟨v, hv⟩ := Finset.sdiff_nonempty_of_card_lt_card (show p.card < e.card by omega)
    obtain ⟨hve, hvp⟩ := Finset.mem_sdiff.mp hv
    refine ⟨v, hve, ?_⟩
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨fun hwv => hvp (hwv ▸ hw), hpe hw⟩
    · simp [Finset.card_erase_of_mem hve, he, hpc]
  · intro v hv
    rfl

variable [Fintype V]

theorem sum_vertexCoefficient_eq_sum_pairs (H : RGraph 3 V) (x : V → ℝ) :
    (∑ v, H.vertexCoefficient x v) =
      ∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, ∏ v ∈ p, x v := by
  unfold vertexCoefficient
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem_eq]
  exact sum_erase_eq_sum_pairs (H.uniform e he) (fun p => ∏ v ∈ p, x v)

/-- Reindexing edge--pair incidences by their pair. -/
theorem sum_pair_incidence (H : RGraph 3 V) (F : Finset V → ℝ) :
    (∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, F p) =
      ∑ p ∈ Finset.univ.powersetCard 2,
        ((H.edges.filter (fun e => p ⊆ e)).card : ℝ) * F p := by
  have hp (e : Finset V) : e.powersetCard 2 =
      (Finset.univ.powersetCard 2).filter (fun p => p ⊆ e) := by
    ext p
    simp [Finset.mem_powersetCard, and_comm]
  calc
    _ = ∑ e ∈ H.edges, ∑ p ∈ Finset.univ.powersetCard 2, if p ⊆ e then F p else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hp e, Finset.sum_filter]
    _ = ∑ p ∈ Finset.univ.powersetCard 2, ∑ e ∈ H.edges, if p ⊆ e then F p else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Finset.sum_filter]
      simp

theorem CodegreeLe.sum_pair_incidence_le {H : RGraph 3 V} {k : ℕ}
    (hH : H.CodegreeLe k) (F : Finset V → ℝ)
    (hF : ∀ p ∈ Finset.univ.powersetCard 2, 0 ≤ F p) :
    (∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, F p) ≤
      k * (∑ p ∈ Finset.univ.powersetCard 2, F p) := by
  rw [sum_pair_incidence, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hcard : (H.edges.filter (fun e => p ⊆ e)).card ≤ k := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    simpa only [codegree, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hH huv
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hF p hp)

/-- Squared weighted-link sum for a triple system of maximum codegree two. -/
theorem CodegreeLe.sum_vertexCoefficient_sq_le {H : RGraph 3 V}
    (hH : H.CodegreeLe 2) (x : V → ℝ) :
    (∑ v, H.vertexCoefficient x v) ^ 2 ≤
      3 * (H.edges.card : ℝ) * (∑ v, (x v) ^ 2) ^ 2 := by
  let P : Finset V → ℝ := fun p => ∏ v ∈ p, x v
  have hinc : (∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, (P p) ^ 2) ≤
      (∑ v, (x v) ^ 2) ^ 2 := by
    have hc := hH.sum_pair_incidence_le (fun p => (P p) ^ 2) (fun p _ => sq_nonneg _)
    have hi := two_mul_sum_pair_products Finset.univ (fun v => (x v) ^ 2)
    simp only [Finset.prod_pow] at hi
    have hn : 0 ≤ ∑ v : V, ((x v) ^ 2) ^ 2 := Finset.sum_nonneg (fun v _ => sq_nonneg _)
    have hb : 2 * (∑ p ∈ Finset.univ.powersetCard 2, (P p) ^ 2) ≤
        (∑ v, (x v) ^ 2) ^ 2 := by
      dsimp [P]
      linarith
    exact hc.trans hb
  have hedge (e : Finset V) (he : e ∈ H.edges) :
      (∑ p ∈ e.powersetCard 2, P p) ^ 2 ≤
        3 * (∑ p ∈ e.powersetCard 2, (P p) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (e.powersetCard 2) (fun _ => (1 : ℝ)) P
    simpa [Finset.card_powersetCard, H.uniform e he] using h
  rw [sum_vertexCoefficient_eq_sum_pairs]
  change (∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, P p) ^ 2 ≤ _
  calc
    _ ≤ (H.edges.card : ℝ) * ∑ e ∈ H.edges, (∑ p ∈ e.powersetCard 2, P p) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq H.edges (fun _ => (1 : ℝ))
        (fun e => ∑ p ∈ e.powersetCard 2, P p)
    _ ≤ (H.edges.card : ℝ) *
        ∑ e ∈ H.edges, 3 * (∑ p ∈ e.powersetCard 2, (P p) ^ 2) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) (Nat.cast_nonneg _)
    _ = 3 * (H.edges.card : ℝ) *
        (∑ e ∈ H.edges, ∑ p ∈ e.powersetCard 2, (P p) ^ 2) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinc (by positivity)

theorem Sparse.sum_vertexCoefficient_sq_le {H : RGraph 3 V} (hH : H.Sparse)
    (hcodeg : H.CodegreeLe 2) (hV : 2 ≤ Fintype.card V) (x : V → ℝ) :
    (∑ v, H.vertexCoefficient x v) ^ 2 ≤
      3 * ((Fintype.card V : ℝ) - 2) * (∑ v, (x v) ^ 2) ^ 2 := by
  have hcard : (H.edges.card : ℝ) ≤ (Fintype.card V : ℝ) - 2 := by
    exact_mod_cast hH.card_edges_le hV
  exact (hcodeg.sum_vertexCoefficient_sq_le x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) (sq_nonneg _))

/-- Reindex the incidences between edges through `u` and their other vertices. -/
theorem sum_link_vertex_incidence (H : RGraph 3 V) (u : V) (F : V → ℝ) :
    (∑ e ∈ H.edges, if u ∈ e then ∑ v ∈ e.erase u, F v else 0) =
      ∑ v ∈ Finset.univ.erase u, (H.codegree u v : ℝ) * F v := by
  have hrow (e : Finset V) :
      (if u ∈ e then ∑ v ∈ e.erase u, F v else 0) =
        ∑ v ∈ Finset.univ.erase u, if u ∈ e ∧ v ∈ e then F v else 0 := by
    by_cases hu : u ∈ e
    · simp only [hu, ite_true, true_and]
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [and_comm]
    · simp [hu]
  calc
    _ = ∑ e ∈ H.edges, ∑ v ∈ Finset.univ.erase u,
        if u ∈ e ∧ v ∈ e then F v else 0 := by simp_rw [hrow]
    _ = ∑ v ∈ Finset.univ.erase u, ∑ e ∈ H.edges,
        if u ∈ e ∧ v ∈ e then F v else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [← Finset.sum_filter]
      simp [codegree]

/-- A graph of maximum degree two has weighted edge sum bounded by the
quadratic mass; here this is applied to the link of a vertex. -/
theorem CodegreeLe.vertexCoefficient_le_sum_sq_erase {H : RGraph 3 V}
    (hH : H.CodegreeLe 2) (x : V → ℝ) (u : V) :
    H.vertexCoefficient x u ≤ ∑ v ∈ Finset.univ.erase u, (x v) ^ 2 := by
  have hrow (e : Finset V) (he : e ∈ H.edges) :
      2 * (if u ∈ e then ∏ v ∈ e.erase u, x v else 0) ≤
        if u ∈ e then ∑ v ∈ e.erase u, (x v) ^ 2 else 0 := by
    by_cases hu : u ∈ e
    · simp only [hu, ite_true]
      have hcard : (e.erase u).card = 2 := by simp [Finset.card_erase_of_mem hu, H.uniform e he]
      obtain ⟨a, b, hab, habeq⟩ := Finset.card_eq_two.mp hcard
      rw [habeq]
      simp only [Finset.prod_pair hab, Finset.sum_pair hab]
      nlinarith [sq_nonneg (x a - x b)]
    · simp [hu]
  have htwice : 2 * H.vertexCoefficient x u ≤
      2 * (∑ v ∈ Finset.univ.erase u, (x v) ^ 2) := by
    unfold vertexCoefficient
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ e ∈ H.edges, if u ∈ e then ∑ v ∈ e.erase u, (x v) ^ 2 else 0 :=
        Finset.sum_le_sum hrow
      _ = ∑ v ∈ Finset.univ.erase u, (H.codegree u v : ℝ) * (x v) ^ 2 :=
        sum_link_vertex_incidence H u _
      _ ≤ ∑ v ∈ Finset.univ.erase u, 2 * (x v) ^ 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have hc := hH (Ne.symm (Finset.mem_erase.mp hv).1)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  linarith

theorem CodegreeLe.vertexCoefficient_le_sum_sq {H : RGraph 3 V}
    (hH : H.CodegreeLe 2) (x : V → ℝ) (u : V) :
    H.vertexCoefficient x u ≤ ∑ v, (x v) ^ 2 := by
  exact (hH.vertexCoefficient_le_sum_sq_erase x u).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun v _ _ => sq_nonneg _))

theorem CodegreeLe.sum_vertexCoefficient_le {H : RGraph 3 V}
    (hH : H.CodegreeLe 2) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (∑ v, H.vertexCoefficient x v) ≤ (∑ v, x v) ^ 2 - ∑ v, (x v) ^ 2 := by
  rw [sum_vertexCoefficient_eq_sum_pairs]
  exact (hH.sum_pair_incidence_le (fun p => ∏ v ∈ p, x v)
    (fun p _ => Finset.prod_nonneg (fun v _ => hx v))).trans_eq
      (two_mul_sum_pair_products Finset.univ x)

end SingleSpectrum.RGraph
