/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteSampling
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Spread bounds for an adaptive one-element-at-a-time selection

If a finite process adds at most one new element per step, and each
specified new element has conditional probability at most `q`, the final
selected set is `(n*q)`-spread. The proof uses a recurrence for the event
that a prescribed set has been selected, rather than enumerating possible
selection times. It allows stopping and freezing the process.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

namespace FiniteLaw

variable {Ω : Type*} [Fintype Ω] {A : Type*} [DecidableEq A]

theorem subset_event_step_le (μ : FiniteLaw Ω) (old : Finset A) (next : Ω → Finset A)
    {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ ω, μ.weight ω ≠ 0 → (next ω \ old).card ≤ 1)
    (hnew : ∀ e, e ∉ old → μ.event (fun ω => e ∈ next ω) ≤ q)
    (F : Finset A) :
    μ.event (fun ω => F ⊆ next ω) ≤
      (if F ⊆ old then (1:ℝ) else 0)+q*∑ e ∈ F, if F.erase e ⊆ old then (1:ℝ) else 0 := by
  classical
  by_cases hF : F ⊆ old
  · simp only [hF,ite_true]
    apply (μ.event_le_one _).trans
    have hsum : 0 ≤ ∑ e ∈ F, if F.erase e ⊆ old then (1:ℝ) else 0 := by
      apply Finset.sum_nonneg
      intro e _
      split_ifs <;> norm_num
    linarith [mul_nonneg hq hsum]
  · simp only [hF,ite_false,zero_add]
    have hcover : μ.event (fun ω => F ⊆ next ω) ≤
        μ.event (fun ω => ∃ e ∈ F, F.erase e ⊆ old ∧ e ∉ old ∧ e ∈ next ω) := by
      apply μ.event_mono_of_support
      intro ω hω hFN
      obtain ⟨e,he,heo⟩ := Finset.not_subset.mp hF
      refine ⟨e,he,?_,heo,hFN he⟩
      intro f hf
      by_contra hfo
      have heN : e ∈ next ω \ old := Finset.mem_sdiff.mpr ⟨hFN he,heo⟩
      have hfN : f ∈ next ω \ old :=
        Finset.mem_sdiff.mpr ⟨hFN (Finset.mem_erase.mp hf).2,hfo⟩
      exact (Finset.mem_erase.mp hf).1 (Finset.card_le_one.mp (hstep ω hω) f hfN e heN)
    calc
      _ ≤ ∑ e ∈ F, μ.event (fun ω => F.erase e ⊆ old ∧ e ∉ old ∧ e ∈ next ω) :=
        hcover.trans (μ.event_exists_le_sum _ _)
      _ ≤ ∑ e ∈ F, q*(if F.erase e ⊆ old then (1:ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro e _
        by_cases herase : F.erase e ⊆ old
        · simp only [herase,ite_true,mul_one]
          by_cases heo : e ∈ old
          · simpa only [heo,not_true_eq_false,and_false,false_and,event_false] using hq
          · exact (μ.event_mono (fun _ h => h.2.2)).trans (hnew e heo)
        · simp only [herase,ite_false,mul_zero,false_and,event_false,le_refl]
      _ = _ := (Finset.mul_sum _ _ _).symm

end FiniteLaw

namespace FiniteChain

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
  {A : Type*} [DecidableEq A] (D : FiniteChain Ω)

theorem subset_event_recurrence (selected : (n : ℕ) → Ω n → Finset A)
    {q : ℝ} (hq : 0 ≤ q) (n : ℕ)
    (hstep : ∀ ω ω', (D.step n ω).weight ω' ≠ 0 →
      (selected (n+1) ω' \ selected n ω).card ≤ 1)
    (hnew : ∀ ω e, e ∉ selected n ω →
      (D.step n ω).event (fun ω' => e ∈ selected (n+1) ω') ≤ q)
    (F : Finset A) :
    (D.law (n+1)).event (fun ω => F ⊆ selected (n+1) ω) ≤
      (D.law n).event (fun ω => F ⊆ selected n ω)+
      q*∑ e ∈ F, (D.law n).event (fun ω => F.erase e ⊆ selected n ω) := by
  classical
  rw [law,FiniteLaw.evolve_event]
  have hbound := (D.law n).expect_mono (fun ω => (D.step n ω).subset_event_step_le
    (selected n ω) (selected (n+1)) hq (hstep ω) (hnew ω) F)
  simpa only [FiniteLaw.expect_add,FiniteLaw.expect_indicator,
    FiniteLaw.expect_const_mul,FiniteLaw.expect_finset_sum] using hbound

/-- Actual finite-chain spread estimate, including adaptive choices and
steps at which no new element is added. -/
theorem subset_event_le_pow (selected : (n : ℕ) → Ω n → Finset A)
    {q : ℝ} {T : ℕ} (hq : 0 ≤ q)
    (hstart : ∀ ω, D.initial.weight ω ≠ 0 → selected 0 ω=∅)
    (hstep : ∀ n, n < T → ∀ ω ω', (D.step n ω).weight ω' ≠ 0 →
      (selected (n+1) ω' \ selected n ω).card ≤ 1)
    (hnew : ∀ n, n < T → ∀ ω e, e ∉ selected n ω →
      (D.step n ω).event (fun ω' => e ∈ selected (n+1) ω') ≤ q) :
    ∀ n, n ≤ T → ∀ F : Finset A,
      (D.law n).event (fun ω => F ⊆ selected n ω) ≤ ((n : ℝ)*q)^F.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro _ F
    by_cases hF : F=∅
    · subst F
      simp only [Finset.empty_subset,FiniteLaw.event_true,Finset.card_empty,pow_zero,le_refl]
    · have hcard : F.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
      have hfalse : (D.law 0).event (fun ω => F ⊆ selected 0 ω) ≤
          (D.law 0).event (fun _ => False) := by
        apply FiniteLaw.event_mono_of_support
        intro ω hω hsub
        have hzero := hstart ω hω
        rw [hzero] at hsub
        exact hF (Finset.subset_empty.mp hsub)
      simpa only [FiniteLaw.event_false,Nat.cast_zero,zero_mul,zero_pow hcard] using hfalse
  | succ n ih =>
    intro hn F
    have hnt : n < T := by omega
    have hbase : 0 ≤ (n : ℝ)*q := mul_nonneg (Nat.cast_nonneg n) hq
    calc
      _ ≤ (D.law n).event (fun ω => F ⊆ selected n ω)+
          q*∑ e ∈ F, (D.law n).event (fun ω => F.erase e ⊆ selected n ω) :=
        D.subset_event_recurrence selected hq n (hstep n hnt) (hnew n hnt) F
      _ ≤ ((n : ℝ)*q)^F.card+q*∑ e ∈ F, ((n : ℝ)*q)^(F.card-1) := by
        apply add_le_add (ih (by omega) F)
        apply mul_le_mul_of_nonneg_left _ hq
        apply Finset.sum_le_sum
        intro e he
        simpa only [Finset.card_erase_of_mem he] using ih (by omega) (F.erase e)
      _ = ((n : ℝ)*q)^F.card+(F.card : ℝ)*((n : ℝ)*q)^(F.card-1)*q := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ ((n : ℝ)*q+q)^F.card :=
        pow_add_mul_le_add_pow hbase (by positivity) F.card
      _ = (((n+1 : ℕ) : ℝ)*q)^F.card := by
        congr 1
        push_cast
        ring

end FiniteChain
end SingleSpectrum
