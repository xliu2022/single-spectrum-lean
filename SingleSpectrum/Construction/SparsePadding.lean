/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.SparseRelabel
public import SingleSpectrum.Construction.SparseSequence
public import Mathlib.Data.Fin.Embedding

/-! # Padding admissible orders by at most three isolated vertices -/

@[expose] public section

namespace SingleSpectrum

open RGraph

/-- Every order at least three is within three vertices above an admissible
Steiner triple system order. -/
theorem exists_admissible_core {n : ℕ} (hn : 3 ≤ n) :
    ∃ N, N ≤ n ∧ n ≤ N + 3 ∧ (N % 6 = 1 ∨ N % 6 = 3) := by
  have hmod := Nat.mod_lt n (by decide : 0 < 6)
  rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨
      n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega) with h | h | h | h | h | h
  · exact ⟨n - 3, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n, le_rfl, by omega, Or.inl h⟩
  · exact ⟨n - 1, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨n, le_rfl, by omega, Or.inr h⟩
  · exact ⟨n - 1, by omega, by omega, Or.inr (by omega)⟩
  · exact ⟨n - 2, by omega, by omega, Or.inr (by omega)⟩

theorem sparse_padding_edge_margin {N n : ℕ} (hNn : N ≤ n)
    (hnN : n ≤ N + 3) (hn : 512 ≤ n) :
    5 * (n : ℝ) ^ 2 / 16 ≤ (N : ℝ) * ((N : ℝ) - 1) / 3 - (N : ℝ) ^ 2 / 64 := by
  have hNn' : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hnN' : (n : ℝ) ≤ N + 3 := by exact_mod_cast hnN
  have hn' : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hprod := mul_nonneg (show (0 : ℝ) ≤ N - n + 3 by linarith)
    (show (0 : ℝ) ≤ N + n - 3 by linarith)
  have hlarge := mul_nonneg (show (0 : ℝ) ≤ n by positivity)
    (show (0 : ℝ) ≤ n - 512 by linarith)
  nlinarith

/-- Pad the repaired union of two Steiner systems to the desired order.
The change from `δ` to `δ/2` leaves every relevant old vertex subset inside
the original medium-sparsity range. -/
theorem exists_sparseBaseWitness_of_padding {δ : ℝ} (hδ : 0 < δ)
    {N n : ℕ} (hNn : N ≤ n) (hnN : n ≤ N + 3) (hn : 512 ≤ n)
    {Q : RGraph 3 (Fin N)} (hlocal : Q.LocallyAdmissible 96)
    (hmedium : ∀ s : Finset (Fin N), 96 ≤ s.card → (s.card : ℝ) ≤ δ * (N : ℝ) →
      ((Q.induce s).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48)
    (hedges : (N : ℝ) * ((N : ℝ) - 1) / 3 - (N : ℝ) ^ 2 / 64 ≤
      (Q.edges.card : ℝ)) :
    ∃ Q' : RGraph 3 (Fin n), SparseBaseWitness (δ / 2) Q' := by
  let f : Fin N ↪ Fin n := Fin.castLEEmb hNn
  refine ⟨Q.map f, hlocal.map f, ?_, ?_⟩
  · intro s hs hsn
    simp only [Fintype.card_fin] at hsn
    rw [induce_map, card_edges_map]
    let t := mapPreimage f s
    have hts : t.card ≤ s.card := card_mapPreimage_le f s
    have hn2 : n ≤ 2 * N := by omega
    have hn2' : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn2
    have hscale : (δ / 2) * (n : ℝ) ≤ δ * (N : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hn2' hδ.le]
    have hts' : (t.card : ℝ) ≤ s.card := by exact_mod_cast hts
    by_cases ht : 96 ≤ t.card
    · have hbound := hmedium t ht (hts'.trans (hsn.trans hscale))
      have hsq : (t.card : ℝ) ^ 2 ≤ (s.card : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) hts' 2
      exact hbound.trans (div_le_div_of_nonneg_right hsq (by norm_num))
    · by_cases ht2 : 2 ≤ t.card
      · have hb := hlocal.2 t ht2 (by omega)
        have hb' : ((Q.induce t).edges.card : ℝ) ≤ 96 := by
          exact_mod_cast (show (Q.induce t).edges.card ≤ 96 by omega)
        have hs' : (96 : ℝ) ≤ s.card := by exact_mod_cast hs
        change ((Q.induce t).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48
        nlinarith [sq_nonneg ((s.card : ℝ) - 96)]
      · have he : (Q.induce t).edges = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro e he
          obtain ⟨he, het⟩ := mem_induce.mp he
          have hc := Finset.card_le_card het
          rw [Q.uniform e he] at hc
          omega
        change ((Q.induce t).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48
        simp only [he, Finset.card_empty, Nat.cast_zero]
        positivity
  · simpa only [Fintype.card_fin, card_edges_map] using
      (sparse_padding_edge_margin hNn hnN hn).trans hedges

end SingleSpectrum
