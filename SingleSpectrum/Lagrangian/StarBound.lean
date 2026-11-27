/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Suspension
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # A common vertex forces Lagrangian below one half

The sharp bound for an `(n + 1)`-uniform hypergraph whose edges all contain
one vertex is `(n / (n + 1))^n`. The strict half bound applies when `n ≥ 2`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

noncomputable def starBound (n : ℕ) : ℝ := ((n : ℝ) / ((n : ℝ) + 1)) ^ n

theorem star_mass_le (n : ℕ) (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((n : ℝ) + 1) * t * (1 - t) ^ n ≤ starBound n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≠ 0 := hn0.ne'
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  let x : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ => t) (fun _ => (1 - t) / n)
  have hx : x ∈ probabilitySimplex (Fin 1 ⊕ Fin n) := by
    constructor
    · intro i
      cases i with
      | inl i => exact ht0
      | inr i => exact div_nonneg (sub_nonneg.mpr ht1) hn0.le
    · simp only [x, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  have hg := simplex_prod_le_inv_card_pow hx
  have hcard : Fintype.card (Fin 1 ⊕ Fin n) = n + 1 := by simp [Nat.add_comm]
  rw [hcard, Fintype.prod_sum_type] at hg
  simp only [x, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, Nat.cast_add, Nat.cast_one] at hg
  have hm := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n by positivity)
  have hl : (((n : ℝ) + 1) * (n : ℝ) ^ n) * (t * ((1 - t) / n) ^ n) =
      ((n : ℝ) + 1) * t * (1 - t) ^ n := by
    rw [div_pow]
    field_simp
  have hr : (((n : ℝ) + 1) * (n : ℝ) ^ n) * (1 / ((n : ℝ) + 1)) ^ (n + 1) =
      starBound n := by
    unfold starBound
    rw [pow_succ, div_pow, div_pow, one_pow]
    field_simp
  rwa [hl, hr] at hm

theorem starBound_lt_half {n : ℕ} (hn : 2 ≤ n) : starBound n < 1 / 2 := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnn : (n : ℝ) ≠ 0 := hn0.ne'
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  have hdennonneg : 0 ≤ 1 / (n : ℝ) := by positivity
  have hb := one_add_mul_self_lt_rpow_one_add
    (s := 1 / (n : ℝ)) (by linarith)
    (by positivity) (p := (n : ℝ)) hn1
  rw [Real.rpow_natCast] at hb
  have hleft : 1 + (n : ℝ) * (1 / (n : ℝ)) = 2 := by field_simp; norm_num
  have hbase : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / n := by field_simp
  rw [hleft, hbase] at hb
  have hprod : (((n : ℝ) + 1) / n) ^ n * starBound n = 1 := by
    unfold starBound
    rw [← mul_pow]
    have hcancel : (((n : ℝ) + 1) / n) * ((n : ℝ) / ((n : ℝ) + 1)) = 1 := by
      field_simp
    rw [hcancel, one_pow]
  have hs : 0 < starBound n := by unfold starBound; positivity
  have hh := mul_lt_mul_of_pos_right hb hs
  rw [hprod] at hh
  linarith

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem polynomial_eq_common_vertex_link {n : ℕ} (H : RGraph (n + 1) V) (v : V)
    (hv : ∀ e ∈ H.edges, v ∈ e) (x : V → ℝ) :
    H.polynomial x = ((n : ℝ) + 1) * x v * (H.linkAt v).polynomial x := by
  have h := H.mul_polynomial_linkAt x v
  have hs : (∑ e ∈ H.edges, if v ∈ e then ∏ z ∈ e, x z else 0) =
      ∑ e ∈ H.edges, ∏ z ∈ e, x z := by
    apply Finset.sum_congr rfl
    intro e he
    rw [ite_eq_left (hv e he)]
  rw [hs] at h
  rw [mul_assoc, h]
  unfold polynomial
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem lagrangian_le_starBound {n : ℕ} (hn : 0 < n) (H : RGraph (n + 1) V) (v : V)
    (hv : ∀ e ∈ H.edges, v ∈ e) : H.lagrangian ≤ starBound n := by
  let : Nonempty V := ⟨v⟩
  apply H.lagrangian_le
  intro x hx
  rw [polynomial_eq_common_vertex_link H v hv]
  have hl := H.polynomial_linkAt_le hx.1 v
  rw [hx.2] at hl
  exact (mul_le_mul_of_nonneg_left hl (mul_nonneg (by positivity) (hx.1 v))).trans
    (star_mass_le n hn (hx.1 v) (simplex_le_one hx v))

theorem lagrangian_lt_half_of_common_vertex {n : ℕ} (hn : 2 ≤ n)
    (H : RGraph (n + 1) V) (v : V) (hv : ∀ e ∈ H.edges, v ∈ e) :
    H.lagrangian < 1 / 2 :=
  (lagrangian_le_starBound (by omega) H v hv).trans_lt (starBound_lt_half hn)

end SingleSpectrum.RGraph
