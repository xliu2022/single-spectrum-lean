/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.PartialSpread
public import SingleSpectrum.Probability.SequentialSpread

/-!
# Conditioning a successful finite selection

This interface turns a finite selection law and a success event of weight
at least one half into an actual partial spread distribution. The success
probability remains an explicit premise of this elementary conditioning
lemma; it is not asserted for a triangle-removal process in this file.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

theorem two_mul_pow_le_double_pow {a : ℝ} (ha : 0 ≤ a) {h : ℕ} (hh : 0 < h) :
    2*a^h ≤ (2*a)^h := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg ha h)
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ h by omega)
  simpa only [pow_one] using hp

theorem exists_partialSpreadDistribution_of_conditioning
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {N : ℕ} {K : ℝ}
    (μ : FiniteLaw Ω) (Q : Ω → RGraph 3 (Fin N)) (good : Finset Ω)
    (hK : 0 ≤ K) (hgood : 1/2 ≤ μ.event (fun ω => ω ∈ good))
    (hcodegree : ∀ ω ∈ good, (Q ω).CodegreeLe 1)
    (hedges : ∀ ω ∈ good, 33*(N : ℝ)^2/200-1 ≤ ((Q ω).edges.card : ℝ))
    (hspread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card=3) →
      μ.event (fun ω => E ⊆ (Q ω).edges) ≤ (K/(N : ℝ))^E.card) :
    Nonempty (PartialSpreadDistribution (2*K) N) := by
  classical
  let e : good ≃ Fin (Fintype.card good) := Fintype.equivFin good
  have hpos : 0 < μ.event (fun ω => ω ∈ good) := by linarith
  refine ⟨{
    sampleSize := Fintype.card good
    law := (μ.condition good hpos).reindex e
    system := fun i => Q (e.symm i).val
    codegree := fun i => hcodegree (e.symm i).val (e.symm i).property
    many_edges := fun i => hedges (e.symm i).val (e.symm i).property
    spread := ?_ }⟩
  intro E hE
  rw [FiniteLaw.reindex_event]
  simp only [Equiv.symm_apply_apply]
  by_cases hzero : E.card=0
  · rw [hzero,pow_zero]
    exact (μ.condition good hpos).event_le_one _
  · calc
      _ ≤ 2*μ.event (fun ω => E ⊆ (Q ω).edges) :=
        μ.condition_event_le_two_mul good hgood _
      _ ≤ 2*(K/(N : ℝ))^E.card :=
        mul_le_mul_of_nonneg_left (hspread E hE) (by norm_num)
      _ ≤ (2*(K/(N : ℝ)))^E.card :=
        two_mul_pow_le_double_pow (div_nonneg hK (Nat.cast_nonneg N)) (by omega)
      _ = (2*K/(N : ℝ))^E.card := by congr 1; ring

end SingleSpectrum
