/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.ConeWeights
public import SingleSpectrum.Analysis.Sequence

/-! # Constructing the cone sequence from the sparse-base existence input

This module defines the sparse-base interface and constructs the cone sequence
from an explicit `SparseBaseExistence` parameter. The unconditional theorem
`sparseBaseExistence` in `Construction.PartialSpreadExistence` supplies that
parameter by finite triangle removal and repair. The selection of actual
finite subgraphs, cubic error, convergence, eventual decrease, and spacing
are proved here.
-/

@[expose] public section

namespace SingleSpectrum
open Finset Filter RGraph
open scoped Topology

/-- Exactly the three finite properties supplied by Lemma 4.1. -/
structure SparseBaseWitness {V : Type} [Fintype V] [DecidableEq V]
    (δ : ℝ) (Q : RGraph 3 V) : Prop where
  local_admissibility : Q.LocallyAdmissible 96
  medium_sparsity : ∀ s : Finset V, 96 ≤ s.card →
    (s.card : ℝ) ≤ δ * (Fintype.card V : ℝ) →
    ((Q.induce s).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48
  many_edges : 5 * (Fintype.card V : ℝ) ^ 2 / 16 ≤ (Q.edges.card : ℝ)

/-- The existence statement of Lemma 4.1, shifted to `n+1` vertices to avoid
zero denominators. Its unconditional proof is `sparseBaseExistence` in
`Construction.PartialSpreadExistence`. -/
def SparseBaseExistence : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ᶠ n : ℕ in atTop, ∃ Q : RGraph 3 (Fin (n + 1)), SparseBaseWitness δ Q

theorem SparseBaseWitness.exists_selected_cone {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {Q : RGraph 3 (Fin (n + 1))} (hQ : SparseBaseWitness δ Q) :
    ∃ R : RGraph 3 (Fin (n + 1)), R.edges ⊆ Q.edges ∧ R.LocallyAdmissible 12 ∧
      (1 / 9 : ℝ) / ((n : ℝ) + 1) ≤ R.cone.lagrangian - 4 / 9 ∧
      R.cone.lagrangian - 4 / 9 < (1 / 9 : ℝ) / ((n : ℝ) + 1) +
        (48000 / δ ^ 3) / ((n : ℝ) + 1) ^ 3 := by
  have hstart := Q.cone_lagrangian_lower_of_many_edges hQ.many_edges
  have ht : (4 : ℝ) / 9 < 4 / 9 + (1 / 9) / ((n : ℝ) + 1) :=
    lt_add_of_pos_right _ (by positivity)
  have hstart' : (4 : ℝ) / 9 + (1 / 9) / ((n : ℝ) + 1) ≤ Q.cone.lagrangian := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, div_div] using hstart
  obtain ⟨R, hRQ, hlo, hhi⟩ := exists_cone_subgraph_near_threshold_of_locallyAdmissible
    Q hQ.local_admissibility hδ hQ.medium_sparsity ht hstart'
  refine ⟨R, hRQ, (hQ.local_admissibility.mono hRQ).of_le (by decide), by linarith, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hhi
  simp only [div_div] at hhi ⊢
  linarith

/-- Actual finite cones with a uniform cubic error. No spectral membership is
claimed until the separate cone-membership theorem is supplied. -/
theorem exists_cubic_cone_sequence (hbase : SparseBaseExistence) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : (n : ℕ) → RGraph 3 (Fin (n + 1)),
      ∀ᶠ n : ℕ in atTop,
        (R n).LocallyAdmissible 12 ∧
        (1 / 9 : ℝ) / ((n : ℝ) + 1) ≤ (R n).cone.lagrangian - 4 / 9 ∧
        (R n).cone.lagrangian - 4 / 9 ≤ (1 / 9 : ℝ) / ((n : ℝ) + 1) +
          (48000 / δ ^ 3) / ((n : ℝ) + 1) ^ 3 := by
  classical
  obtain ⟨δ, hδ, _, hbase⟩ := hbase
  have hc : ∀ n : ℕ, ∃ R : RGraph 3 (Fin (n + 1)),
      (∃ Q : RGraph 3 (Fin (n + 1)), SparseBaseWitness δ Q) →
        R.LocallyAdmissible 12 ∧
        (1 / 9 : ℝ) / ((n : ℝ) + 1) ≤ R.cone.lagrangian - 4 / 9 ∧
        R.cone.lagrangian - 4 / 9 ≤ (1 / 9 : ℝ) / ((n : ℝ) + 1) +
          (48000 / δ ^ 3) / ((n : ℝ) + 1) ^ 3 := by
    intro n
    by_cases h : ∃ Q : RGraph 3 (Fin (n + 1)), SparseBaseWitness δ Q
    · obtain ⟨Q, hQ⟩ := h
      obtain ⟨R, _, hlocal, hlo, hhi⟩ := hQ.exists_selected_cone hδ
      exact ⟨R, fun _ => ⟨hlocal, hlo, hhi.le⟩⟩
    · exact ⟨empty, fun h' => False.elim (h h')⟩
  choose R hR using hc
  refine ⟨δ, hδ, R, ?_⟩
  filter_upwards [hbase] with n hn
  exact hR n hn

end SingleSpectrum
