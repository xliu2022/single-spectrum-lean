/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import SingleSpectrum.CommonTactics
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Elementary probability on a finite sample space

All probabilities here are finite sums of nonnegative real weights whose
sum is one. No measure-theoretic probability or independence axioms are
used: independent sampling is the explicit product of two weight vectors.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace FiniteLaw

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

def expect (μ : FiniteLaw Ω) (X : Ω → ℝ) : ℝ := ∑ ω, μ.weight ω * X ω

noncomputable def event (μ : FiniteLaw Ω) (P : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if P ω then μ.weight ω else 0

theorem expect_nonneg (μ : FiniteLaw Ω) {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ μ.expect X :=
  Finset.sum_nonneg (fun ω _ => mul_nonneg (μ.nonneg ω) (hX ω))

theorem expect_mono (μ : FiniteLaw Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω))

theorem expect_congr_of_support (μ : FiniteLaw Ω) {X Y : Ω → ℝ}
    (h : ∀ ω, μ.weight ω ≠ 0 → X ω = Y ω) : μ.expect X = μ.expect Y := by
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : μ.weight ω = 0
  · simp only [hω,zero_mul]
  · rw [h ω hω]

@[simp] theorem expect_const (μ : FiniteLaw Ω) (a : ℝ) :
    μ.expect (fun _ => a) = a := by
  simp only [expect, ← Finset.sum_mul, μ.total, one_mul]

theorem expect_add (μ : FiniteLaw Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ : FiniteLaw Ω) (X Y : Ω → ℝ) :
    μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (μ : FiniteLaw Ω) (X : Ω → ℝ) (a : ℝ) :
    μ.expect (fun ω => X ω * a) = μ.expect X * a := by
  simp only [expect, ← mul_assoc, Finset.sum_mul]

theorem expect_const_mul (μ : FiniteLaw Ω) (a : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => a * X ω) = a * μ.expect X := by
  simp only [expect, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expect_finset_sum (μ : FiniteLaw Ω) {I : Type*} (s : Finset I)
    (X : I → Ω → ℝ) :
    μ.expect (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, μ.expect (X i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_indicator (μ : FiniteLaw Ω) (P : Ω → Prop) [DecidablePred P] :
    μ.expect (fun ω => if P ω then 1 else 0) = μ.event P := by
  simp only [expect, event, mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]

theorem event_nonneg (μ : FiniteLaw Ω) (P : Ω → Prop) : 0 ≤ μ.event P := by
  classical
  apply Finset.sum_nonneg
  intro ω _
  by_cases h : P ω <;> simp only [h, ite_true, ite_false]
  · exact μ.nonneg ω
  · exact le_rfl

theorem event_le_one (μ : FiniteLaw Ω) (P : Ω → Prop) : μ.event P ≤ 1 := by
  classical
  calc
    μ.event P ≤ ∑ ω, μ.weight ω := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : P ω <;> simp only [h, ite_true, ite_false]
      · exact le_rfl
      · exact μ.nonneg ω
    _ = 1 := μ.total

theorem event_congr (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    μ.event P = μ.event Q := by
  classical
  simp only [event, h]

theorem event_mono (μ : FiniteLaw Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    μ.event P ≤ μ.event Q := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω
  · simp only [hP, h ω hP, ite_true]
    exact le_rfl
  · by_cases hQ : Q ω <;> simp only [hP, hQ, ite_false, ite_true]
    · exact μ.nonneg ω
    · exact le_rfl

theorem event_mono_of_support (μ : FiniteLaw Ω) {P Q : Ω → Prop}
    (h : ∀ ω, μ.weight ω ≠ 0 → P ω → Q ω) : μ.event P ≤ μ.event Q := by
  classical
  apply Finset.sum_le_sum
  intro ω _
  by_cases hw : μ.weight ω=0
  · simp only [hw,ite_self,le_refl]
  · by_cases hP : P ω
    · simp only [hP,h ω hw hP,ite_true,le_refl]
    · by_cases hQ : Q ω <;> simp only [hP,hQ,ite_false,ite_true]
      · exact μ.nonneg ω
      · exact le_rfl

@[simp] theorem event_false (μ : FiniteLaw Ω) : μ.event (fun _ => False) = 0 := by
  simp [event]

@[simp] theorem event_true (μ : FiniteLaw Ω) : μ.event (fun _ => True) = 1 := by
  simp only [event, ite_true, μ.total]

theorem event_compl (μ : FiniteLaw Ω) (P : Ω → Prop) :
    μ.event (fun ω => ¬ P ω) = 1 - μ.event P := by
  classical
  have h : μ.event (fun ω => ¬ P ω) + μ.event P = 1 := by
    rw [event, event, ← Finset.sum_add_distrib]
    calc
      _ = ∑ ω, μ.weight ω := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases h : P ω <;> simp [h]
      _ = 1 := μ.total
  linarith

/-- The finite union bound, proved pointwise before summing the weights. -/
theorem event_exists_le_sum (μ : FiniteLaw Ω) {I : Type*} (s : Finset I)
    (P : I → Ω → Prop) :
    μ.event (fun ω => ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, μ.event (P i) := by
  classical
  calc
    μ.event (fun ω => ∃ i ∈ s, P i ω) ≤
        ∑ ω, ∑ i ∈ s, if P i ω then μ.weight ω else 0 := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : ∃ i ∈ s, P i ω
      · simp only [h, ite_true]
        obtain ⟨i,hi,hPi⟩ := h
        have hnonneg (j : I) (_ : j ∈ s) : 0 ≤ if P j ω then μ.weight ω else 0 := by
          split_ifs <;> first | exact μ.nonneg ω | exact le_rfl
        simpa only [hPi, ite_true] using Finset.single_le_sum hnonneg hi
      · simp only [h, ite_false]
        apply Finset.sum_nonneg
        intro i _
        split_ifs <;> first | exact μ.nonneg ω | exact le_rfl
    _ = ∑ i ∈ s, μ.event (P i) := by
      rw [Finset.sum_comm]
      rfl

/-- Linearity of expectation for the number of recorded finite events. -/
theorem expect_card_filter (μ : FiniteLaw Ω) {I : Type*} (s : Finset I)
    (P : I → Ω → Prop) [∀ i ω, Decidable (P i ω)] :
    μ.expect (fun ω => ((s.filter (fun i => P i ω)).card : ℝ)) =
      ∑ i ∈ s, μ.event (P i) := by
  classical
  simp only [expect, Finset.natCast_card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P i ω <;> simp [h]

/-- Independent finite sampling is an explicit product law. -/
def prod (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') : FiniteLaw (Ω × Ω') where
  weight := fun ω => μ.weight ω.1 * ν.weight ω.2
  nonneg := fun ω => mul_nonneg (μ.nonneg ω.1) (ν.nonneg ω.2)
  total := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, μ.total, ν.total]
    norm_num

@[simp] theorem prod_weight (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (ω : Ω × Ω') :
    (μ.prod ν).weight ω = μ.weight ω.1 * ν.weight ω.2 := rfl

theorem prod_event (μ : FiniteLaw Ω) (ν : FiniteLaw Ω') (P : Ω → Prop) (Q : Ω' → Prop) :
    (μ.prod ν).event (fun ω => P ω.1 ∧ Q ω.2) = μ.event P * ν.event Q := by
  classical
  simp only [event, prod_weight, Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro ω' _
  by_cases hP : P ω <;> by_cases hQ : Q ω' <;> simp [hP,hQ]

/-- One adaptive step: the second law may depend on the first outcome. -/
def chain (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') : FiniteLaw (Ω × Ω') where
  weight := fun ω => μ.weight ω.1 * (ν ω.1).weight ω.2
  nonneg := fun ω => mul_nonneg (μ.nonneg ω.1) ((ν ω.1).nonneg ω.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,FiniteLaw.total,mul_one]

theorem chain_expect (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (X : Ω × Ω' → ℝ) :
    (μ.chain ν).expect X = μ.expect (fun ω => (ν ω).expect (fun a => X (ω,a))) := by
  simp only [expect,chain,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- A first-moment selection lemma. If an exceptional event has weight at
most one half and a nonnegative cost has expectation below `t/2`, some
nonexceptional outcome has cost at most `t`. -/
theorem exists_good_of_expect_lt (μ : FiniteLaw Ω) (P : Ω → Prop) (X : Ω → ℝ)
    (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t)
    (hP : μ.event P ≤ 1/2) (hE : μ.expect X < t/2) :
    ∃ ω, ¬ P ω ∧ X ω ≤ t := by
  classical
  by_contra h
  have hlarge (ω : Ω) (hω : ¬ P ω) : t < X ω := by
    apply lt_of_not_ge
    intro hle
    exact h ⟨ω,hω,hle⟩
  have hpoint (ω : Ω) : (if ¬ P ω then (1:ℝ) else 0) * t ≤ X ω := by
    by_cases hω : P ω
    · simpa only [hω, not_true_eq_false, ite_false, zero_mul] using hX ω
    · simpa only [hω, not_false_eq_true, ite_true, one_mul] using (hlarge ω hω).le
  have hbound := μ.expect_mono hpoint
  rw [μ.expect_mul_const, μ.expect_indicator, μ.event_compl] at hbound
  have hhalf := mul_le_mul_of_nonneg_right hP ht.le
  nlinarith

end FiniteLaw
end SingleSpectrum
