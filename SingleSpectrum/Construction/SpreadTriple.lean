/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Steiner
public import SingleSpectrum.Probability.FiniteLaw
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Finite spread distributions of triple systems

This core contains no covering, density, or quasirandomness assumption. It
records just a finite law and its spread estimate. The two-sample union
and overlap estimates therefore apply equally to full Steiner systems and
to partial systems produced by a triangle-removal process.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

/-- A finite distribution satisfying a spread estimate for every fixed
family of triples. This structure asserts no existence theorem. -/
structure SpreadTripleDistribution (K : ℝ) (N : ℕ) where
  sampleSize : ℕ
  law : FiniteLaw (Fin sampleSize)
  system : Fin sampleSize → RGraph 3 (Fin N)
  spread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
    law.event (fun ω => E ⊆ (system ω).edges) ≤ (K / (N : ℝ)) ^ E.card

namespace SpreadTripleDistribution

variable {K : ℝ} {N : ℕ} (D : SpreadTripleDistribution K N)

abbrev unionLaw := D.law.prod D.law

def unionSystem (ω : Fin D.sampleSize × Fin D.sampleSize) : RGraph 3 (Fin N) :=
  (D.system ω.1).edgeUnion (D.system ω.2)

theorem unionSystem_codegree
    (hcodegree : ∀ ω, (D.system ω).CodegreeLe 1)
    (ω : Fin D.sampleSize × Fin D.sampleSize) :
    (D.unionSystem ω).CodegreeLe 2 := by
  intro u v huv
  have h := codegree_edgeUnion_le (D.system ω.1) (D.system ω.2) u v
  have h₁ := hcodegree ω.1 huv
  have h₂ := hcodegree ω.2 huv
  exact h.trans (by omega)

/-- Equation (4.3), before the optional padding by isolated vertices. -/
theorem union_spread (hK : 0 ≤ K) (E : Finset (Finset (Fin N)))
    (hE : ∀ e ∈ E, e.card = 3) :
    D.unionLaw.event (fun ω => E ⊆ (D.unionSystem ω).edges) ≤
      (2 * K / (N : ℝ)) ^ E.card := by
  classical
  have hp : 0 ≤ K / (N : ℝ) := div_nonneg hK (Nat.cast_nonneg N)
  have hcover : D.unionLaw.event (fun ω => E ⊆ (D.unionSystem ω).edges) ≤
      D.unionLaw.event (fun ω => ∃ A ∈ E.powerset,
        A ⊆ (D.system ω.1).edges ∧ E \ A ⊆ (D.system ω.2).edges) := by
    apply D.unionLaw.event_mono
    intro ω hω
    refine ⟨E ∩ (D.system ω.1).edges, Finset.mem_powerset.mpr Finset.inter_subset_left,
      Finset.inter_subset_right, ?_⟩
    intro e he
    obtain ⟨heE,heA⟩ := Finset.mem_sdiff.mp he
    have hu : e ∈ (D.system ω.1).edges ∪ (D.system ω.2).edges := hω heE
    rcases Finset.mem_union.mp hu with h | h
    · exact (heA (Finset.mem_inter.mpr ⟨heE,h⟩)).elim
    · exact h
  calc
    D.unionLaw.event (fun ω => E ⊆ (D.unionSystem ω).edges) ≤
        ∑ A ∈ E.powerset, D.unionLaw.event (fun ω =>
          A ⊆ (D.system ω.1).edges ∧ E \ A ⊆ (D.system ω.2).edges) :=
      hcover.trans (D.unionLaw.event_exists_le_sum _ _)
    _ ≤ ∑ _A ∈ E.powerset, (K / (N : ℝ)) ^ E.card := by
      apply Finset.sum_le_sum
      intro A hA
      have hAE := Finset.mem_powerset.mp hA
      rw [unionLaw,D.law.prod_event D.law
        (fun ω => A ⊆ (D.system ω).edges) (fun ω => E \ A ⊆ (D.system ω).edges)]
      have h1 := D.spread A (fun e he => hE e (hAE he))
      have h2 := D.spread (E \ A) (fun e he => hE e (Finset.mem_sdiff.mp he).1)
      have hm := mul_le_mul h1 h2 (D.law.event_nonneg _) (pow_nonneg hp _)
      apply hm.trans_eq
      rw [← pow_add]
      congr 1
      have hc := Finset.card_sdiff_add_card_eq_card hAE
      omega
    _ = ((2 : ℝ) * (K / (N : ℝ))) ^ E.card := by
      simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow]
    _ = (2 * K / (N : ℝ)) ^ E.card := by
      congr 1
      ring

def overlap (ω : Fin D.sampleSize × Fin D.sampleSize) : ℝ :=
  (((D.system ω.1).edges ∩ (D.system ω.2).edges).card : ℝ)

theorem overlap_nonneg (ω : Fin D.sampleSize × Fin D.sampleSize) : 0 ≤ D.overlap ω :=
  Nat.cast_nonneg _

theorem unionSystem_edge_count (ω : Fin D.sampleSize × Fin D.sampleSize) :
    ((D.unionSystem ω).edges.card : ℝ) + D.overlap ω =
      ((D.system ω.1).edges.card : ℝ) + ((D.system ω.2).edges.card : ℝ) := by
  change (((D.system ω.1).edges ∪ (D.system ω.2).edges).card : ℝ)+
      (((D.system ω.1).edges ∩ (D.system ω.2).edges).card : ℝ)=_
  exact_mod_cast Finset.card_union_add_card_inter (D.system ω.1).edges (D.system ω.2).edges

theorem expected_overlap_le (hK : 0 ≤ K) :
    D.unionLaw.expect D.overlap ≤ (N.choose 3 : ℝ) * (K / (N : ℝ)) ^ 2 := by
  classical
  let T := (complete : RGraph 3 (Fin N)).edges
  have hfilter (ω : Fin D.sampleSize × Fin D.sampleSize) :
      T.filter (fun e => e ∈ (D.system ω.1).edges ∧ e ∈ (D.system ω.2).edges) =
        (D.system ω.1).edges ∩ (D.system ω.2).edges := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨mem_complete.mpr ((D.system ω.1).uniform e h.1),h⟩
  have hE := D.unionLaw.expect_card_filter T (fun e ω =>
    e ∈ (D.system ω.1).edges ∧ e ∈ (D.system ω.2).edges)
  have hrewrite : D.unionLaw.expect D.overlap =
      ∑ e ∈ T, D.unionLaw.event (fun ω =>
        e ∈ (D.system ω.1).edges ∧ e ∈ (D.system ω.2).edges) := by
    change D.unionLaw.expect (fun ω =>
      (((D.system ω.1).edges ∩ (D.system ω.2).edges).card : ℝ))=_
    simpa only [hfilter] using hE
  rw [hrewrite]
  calc
    _ ≤ ∑ _e ∈ T, (K / (N : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro e he
      have he3 : e.card = 3 := mem_complete.mp he
      have hp : D.law.event (fun ω => e ∈ (D.system ω).edges) ≤ K / (N : ℝ) := by
        simpa only [Finset.mem_singleton, forall_eq, Finset.singleton_subset_iff,
          Finset.card_singleton, pow_one] using D.spread {e} (by simpa using he3)
      rw [unionLaw,D.law.prod_event D.law
        (fun ω => e ∈ (D.system ω).edges) (fun ω => e ∈ (D.system ω).edges),pow_two]
      exact mul_le_mul hp hp (D.law.event_nonneg _)
        (div_nonneg hK (Nat.cast_nonneg N))
    _ = (N.choose 3 : ℝ) * (K / (N : ℝ)) ^ 2 := by
      simp [T]

theorem expected_overlap_le_linear (hK : 0 ≤ K) (hN : 0 < N) :
    D.unionLaw.expect D.overlap ≤ K ^ 2 * (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hchoose : (N.choose 3 : ℝ) ≤ (N : ℝ)^3 / 6 := by
    exact Nat.choose_le_pow_div (α := ℝ) 3 N
  calc
    D.unionLaw.expect D.overlap ≤ (N.choose 3 : ℝ) * (K / (N : ℝ)) ^ 2 :=
      D.expected_overlap_le hK
    _ ≤ ((N : ℝ)^3 / 6) * (K / (N : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)
    _ = K ^ 2 * (N : ℝ) / 6 := by field_simp [hN'.ne']
    _ ≤ K ^ 2 * (N : ℝ) := by nlinarith [mul_nonneg (sq_nonneg K) hN'.le]

end SpreadTripleDistribution
end SingleSpectrum
