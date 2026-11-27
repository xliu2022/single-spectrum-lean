/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Sparsity
public import SingleSpectrum.Lagrangian.Support
public import Mathlib.Data.Fintype.EquivFin

/-! # The universal Lagrangian bound for sparse triple systems

This proves Liu--Mubayi, Lemma 3.4: the unnormalized cubic is at most `1 / 27`.
In the normalization used here the Lagrangian is at most `2 / 9`.
Minimal optimal supports are two-covered; sparsity then forces exactly three
vertices whenever the Lagrangian is positive.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

/-- The three-variable arithmetic--geometric mean bound in cubic form. -/
theorem six_mul_three_product_le_two_ninths {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1) :
    6 * a * b * c ≤ 2 / 9 := by
  have hc1 : c ≤ 1 := by linarith
  have hab : a + b = 1 - c := by linarith
  have hp : 4 * (a * b * c) ≤ c * (1 - c) ^ 2 := by
    rw [← hab]
    nlinarith [mul_nonneg (sq_nonneg (a - b)) hc]
  have hcube : 3 * c * (1 - c) ^ 2 ≤ 4 / 9 := by
    have hn : 0 ≤ (3 * c - 1) ^ 2 * (4 - 3 * c) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith
  nlinarith

theorem polynomial_complete_three (x : Fin 3 → ℝ) :
    (complete : RGraph 3 (Fin 3)).polynomial x = 6 * x 0 * x 1 * x 2 := by
  have he : (complete : RGraph 3 (Fin 3)).edges = {{0, 1, 2}} := by decide
  simp [polynomial, he]
  ring

theorem lagrangian_complete_three :
    (complete : RGraph 3 (Fin 3)).lagrangian = 2 / 9 := by
  apply le_antisymm
  · apply lagrangian_le
    intro x hx
    rw [polynomial_complete_three]
    apply six_mul_three_product_le_two_ninths (hx.1 0) (hx.1 1) (hx.1 2)
    simpa [Fin.sum_univ_succ, add_assoc] using hx.2
  · have h := (complete : RGraph 3 (Fin 3)).normalized_edge_count_le_lagrangian
    norm_num at h ⊢
    exact h

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem lagrangian_le_two_ninths_of_card_eq_three (H : RGraph 3 V)
    (hV : Fintype.card V = 3) : H.lagrangian ≤ 2 / 9 := by
  let f := Fintype.equivFinOfCardEq hV
  let g : Hom H (complete : RGraph 3 (Fin 3)) := {
    toFun := f
    map_edge := by
      intro e he
      apply mem_complete.mpr
      rw [Finset.card_image_of_injective _ f.injective, H.uniform e he] }
  exact g.lagrangian_le.trans_eq lagrangian_complete_three

/-- Every sparse triple system has normalized Lagrangian at most `2 / 9`. -/
theorem Sparse.lagrangian_le_two_ninths {H : RGraph 3 V} (hH : H.Sparse) :
    H.lagrangian ≤ 2 / 9 := by
  cases isEmpty_or_nonempty V
  · norm_num
  · by_cases hpos : 0 < H.lagrangian
    · obtain ⟨x, hx⟩ := H.exists_minimal_optimal
      have hpos' : 0 < (H.restrict (weightSupport x)).lagrangian := by
        rwa [hx.restrict_lagrangian]
      have hcard := (hH.restrict (weightSupport x)).card_eq_three_of_twoCovered
        hx.restrict_twoCovered (edges_nonempty_of_lagrangian_pos _ hpos')
      have hbound := lagrangian_le_two_ninths_of_card_eq_three
        (H.restrict (weightSupport x)) hcard
      rwa [hx.restrict_lagrangian] at hbound
    · have hnonpos : H.lagrangian ≤ 0 := le_of_not_gt hpos
      linarith

theorem Sparse.polynomial_le_two_ninths {H : RGraph 3 V} (hH : H.Sparse)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ 2 / 9 :=
  (H.polynomial_le_lagrangian hx).trans hH.lagrangian_le_two_ninths

/-- Liu--Mubayi, Lemma 3.4, with the unnormalized edge polynomial. -/
theorem Sparse.edge_sum_le_one_twenty_seventh {H : RGraph 3 V} (hH : H.Sparse)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    (∑ e ∈ H.edges, ∏ v ∈ e, x v) ≤ 1 / 27 := by
  have h := hH.polynomial_le_two_ninths hx
  norm_num [polynomial] at h
  linarith

end SingleSpectrum.RGraph
