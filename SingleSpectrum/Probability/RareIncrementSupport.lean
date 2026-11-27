/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteChain

/-! # Rare increments with bounds only on possible transitions -/

@[expose] public section

namespace SingleSpectrum.FiniteLaw

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

theorem event_congr_of_support (μ : FiniteLaw Ω) {P Q : Ω → Prop}
    (h : ∀ ω, μ.weight ω ≠ 0 → (P ω ↔ Q ω)) : μ.event P=μ.event Q :=
  le_antisymm (μ.event_mono_of_support (fun ω hω => (h ω hω).mp))
    (μ.event_mono_of_support (fun ω hω => (h ω hω).mpr))

theorem expect_exp_centered_le_of_rare_on_support (μ : FiniteLaw Ω)
    {X : Ω → ℝ} {B p θ : ℝ} (hB : 0 ≤ B)
    (hX : ∀ ω, μ.weight ω ≠ 0 → |X ω| ≤ B)
    (hp : μ.event (fun ω => X ω ≠ 0) ≤ p) (hθ : |θ| * (2*B) ≤ 1) :
    μ.expect (fun ω => Real.exp (θ*(X ω-μ.expect X))) ≤ Real.exp (θ^2*(B^2*p)) := by
  classical
  let Y : Ω → ℝ := fun ω => if μ.weight ω=0 then 0 else X ω
  have hYX (ω : Ω) (hω : μ.weight ω ≠ 0) : Y ω=X ω := by simp only [Y,hω,ite_false]
  have hmean : μ.expect Y=μ.expect X := μ.expect_congr_of_support hYX
  have hY (ω : Ω) : |Y ω| ≤ B := by
    by_cases hω : μ.weight ω=0
    · simpa only [Y,hω,ite_true,abs_zero] using hB
    · simpa only [hYX ω hω] using hX ω hω
  have hrare : μ.event (fun ω => Y ω ≠ 0) ≤ p := by
    apply (μ.event_mono_of_support (fun ω hω hY => ?_)).trans hp
    rw [hYX ω hω] at hY
    exact hY
  calc
    _ = μ.expect (fun ω => Real.exp (θ*(Y ω-μ.expect Y))) := by
      apply μ.expect_congr_of_support
      intro ω hω
      rw [hYX ω hω,hmean]
    _ ≤ _ := μ.expect_exp_centered_le_of_rare hB hY hrare hθ

theorem event_or_le (μ : FiniteLaw Ω) (P Q : Ω → Prop) :
    μ.event (fun ω => P ω ∨ Q ω) ≤ μ.event P+μ.event Q := by
  classical
  rw [event,event,event,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp only [hP,hQ,or_self,
    or_true,or_false,ite_true,ite_false] <;> linarith [μ.nonneg ω]

theorem event_abs_ge_le (μ : FiniteLaw Ω) (X : Ω → ℝ) (a : ℝ) :
    μ.event (fun ω => a ≤ |X ω|) ≤
      μ.event (fun ω => a ≤ X ω)+μ.event (fun ω => a ≤ -X ω) := by
  apply (μ.event_mono (P := fun ω => a ≤ |X ω|)
    (Q := fun ω => a ≤ X ω ∨ a ≤ -X ω) ?_).trans (μ.event_or_le _ _)
  intro ω hω
  rcases le_total 0 (X ω) with hpos | hneg
  · exact Or.inl (by simpa only [abs_of_nonneg hpos] using hω)
  · exact Or.inr (by simpa only [abs_of_nonpos hneg] using hω)

end SingleSpectrum.FiniteLaw

namespace SingleSpectrum.FiniteChain

open scoped BigOperators

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (D : FiniteChain Ω)

theorem centered_rare_mgf_on_support (S : (n : ℕ) → Ω n → ℝ)
    (X : (n : ℕ) → Ω n → Ω (n+1) → ℝ) (p : ℕ → ℝ) {B θ : ℝ}
    (hB : 0 ≤ B) (hθ : |θ| * (2*B) ≤ 1)
    (hinit : ∀ ω, S 0 ω=0)
    (hrec : ∀ n ω ω', (D.step n ω).weight ω' ≠ 0 → S (n+1) ω'-S n ω=
      X n ω ω'-(D.step n ω).expect (X n ω))
    (hX : ∀ n ω ω', (D.step n ω).weight ω' ≠ 0 → |X n ω ω'| ≤ B)
    (hp : ∀ n ω, (D.step n ω).event (fun ω' => X n ω ω' ≠ 0) ≤ p n)
    (n : ℕ) :
    (D.law n).expect (fun ω => Real.exp (θ*S n ω)) ≤
      Real.exp (θ^2*(B^2*∑ i ∈ Finset.range n, p i)) := by
  have h := D.score_mgf S (fun i => B^2*p i) (θ := θ) (by
      simp only [hinit,mul_zero,Real.exp_zero,D.initial.expect_const,le_refl]) (by
      intro i ω
      rw [(D.step i ω).expect_congr_of_support (X := fun ω' =>
        Real.exp (θ*(S (i+1) ω'-S i ω))) (Y := fun ω' =>
        Real.exp (θ*(X i ω ω'-(D.step i ω).expect (X i ω))))
        (fun ω' hω' => by rw [hrec i ω ω' hω'])]
      exact (D.step i ω).expect_exp_centered_le_of_rare_on_support hB (hX i ω) (hp i ω) hθ) n
  simpa only [← Finset.mul_sum] using h

end SingleSpectrum.FiniteChain
