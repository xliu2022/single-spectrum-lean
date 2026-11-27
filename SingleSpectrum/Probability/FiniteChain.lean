/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.RareIncrement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Adaptive finite chains and exponential moments

State spaces may change with the time index, so this interface includes
finite history spaces. Each transition is an actual normalized finite law.
The exponential bound is multiplied through the transitions by finite
Fubini; neither independence nor a measure-theoretic martingale theorem is
assumed. The last theorem retains the `O(1/N)` probability of a nonzero
increment needed for a triangle-removal process.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

namespace FiniteLaw

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- The marginal after one adaptive finite transition. -/
def evolve (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') : FiniteLaw Ω' where
  weight b := ∑ a, μ.weight a * (ν a).weight b
  nonneg b := Finset.sum_nonneg (fun a _ => mul_nonneg (μ.nonneg a) ((ν a).nonneg b))
  total := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,FiniteLaw.total,mul_one]

theorem evolve_expect (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (X : Ω' → ℝ) :
    (μ.evolve ν).expect X = μ.expect (fun a => (ν a).expect X) := by
  simp only [expect,evolve,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem evolve_event (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (P : Ω' → Prop) :
    (μ.evolve ν).event P=μ.expect (fun a => (ν a).event P) := by
  classical
  rw [← (μ.evolve ν).expect_indicator,μ.evolve_expect]
  simp only [FiniteLaw.expect_indicator]

/-- One conditional exponential bound multiplies the previous bound. -/
theorem evolve_expect_exp_le (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω')
    (X : Ω → ℝ) (Y : Ω' → ℝ) {a b : ℝ}
    (hX : μ.expect (fun ω => Real.exp (X ω)) ≤ a)
    (hY : ∀ ω, (ν ω).expect (fun v => Real.exp (Y v-X ω)) ≤ b)
    (hb : 0 ≤ b) :
    (μ.evolve ν).expect (fun v => Real.exp (Y v)) ≤ a*b := by
  rw [μ.evolve_expect]
  have heq : μ.expect (fun ω => (ν ω).expect (fun v => Real.exp (Y v))) =
      μ.expect (fun ω => Real.exp (X ω)*(ν ω).expect (fun v => Real.exp (Y v-X ω))) := by
    congr 1
    funext ω
    rw [← (ν ω).expect_const_mul]
    congr 1
    funext v
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  calc
    _ ≤ μ.expect (fun ω => Real.exp (X ω)*b) :=
      μ.expect_mono (fun ω => mul_le_mul_of_nonneg_left (hY ω) (Real.exp_pos _).le)
    _ = μ.expect (fun ω => Real.exp (X ω))*b := μ.expect_mul_const _ _
    _ ≤ a*b := mul_le_mul_of_nonneg_right hX hb

end FiniteLaw

/-- A finite initial law and a finite adaptive transition at every time. -/
structure FiniteChain (Ω : ℕ → Type*) [∀ n, Fintype (Ω n)] where
  initial : FiniteLaw (Ω 0)
  step : ∀ n, Ω n → FiniteLaw (Ω (n+1))

namespace FiniteChain

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (D : FiniteChain Ω)

def law (D : FiniteChain Ω) : (n : ℕ) → FiniteLaw (Ω n)
  | 0 => D.initial
  | n+1 => (law D n).evolve (D.step n)

/-- Finite-kernel multiplication of the conditional mgf estimates. -/
theorem score_mgf (S : (n : ℕ) → Ω n → ℝ) (v : ℕ → ℝ) {θ : ℝ}
    (hinit : D.initial.expect (fun ω => Real.exp (θ*S 0 ω)) ≤ 1)
    (hstep : ∀ n ω, (D.step n ω).expect
      (fun ω' => Real.exp (θ*(S (n+1) ω'-S n ω))) ≤ Real.exp (θ^2*v n))
    (n : ℕ) :
    (D.law n).expect (fun ω => Real.exp (θ*S n ω)) ≤
      Real.exp (θ^2*∑ i ∈ Finset.range n, v i) := by
  induction n with
  | zero => simpa only [law,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero] using hinit
  | succ n ih =>
    change ((D.law n).evolve (D.step n)).expect _ ≤ _
    calc
      _ ≤ Real.exp (θ^2*∑ i ∈ Finset.range n, v i)*Real.exp (θ^2*v n) := by
        apply FiniteLaw.evolve_expect_exp_le _ _
          (fun ω => θ*S n ω) (fun ω => θ*S (n+1) ω) ih
        · intro ω
          simpa only [mul_sub] using hstep n ω
        · exact (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add,Finset.sum_range_succ]
        congr 1
        ring

/-- Exponential Markov after finite-kernel iteration. -/
theorem score_tail (S : (n : ℕ) → Ω n → ℝ) (v : ℕ → ℝ) {θ a : ℝ}
    (hθ : 0 ≤ θ)
    (hinit : D.initial.expect (fun ω => Real.exp (θ*S 0 ω)) ≤ 1)
    (hstep : ∀ n ω, (D.step n ω).expect
      (fun ω' => Real.exp (θ*(S (n+1) ω'-S n ω))) ≤ Real.exp (θ^2*v n))
    (n : ℕ) :
    (D.law n).event (fun ω => a ≤ S n ω) ≤
      Real.exp (-θ*a+θ^2*∑ i ∈ Finset.range n, v i) := by
  calc
    _ ≤ Real.exp (-θ*a)*(D.law n).expect (fun ω => Real.exp (θ*S n ω)) :=
      (D.law n).event_ge_le_exp_mul_expect _ hθ
    _ ≤ Real.exp (-θ*a)*Real.exp (θ^2*∑ i ∈ Finset.range n, v i) :=
      mul_le_mul_of_nonneg_left (D.score_mgf S v hinit hstep n) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

/-- A chain of centered rare increments has accumulated variance parameter
`B² * Σ pᵢ`. This is the estimate that plain bounded-jump Azuma discards. -/
theorem centered_rare_mgf (S : (n : ℕ) → Ω n → ℝ)
    (X : (n : ℕ) → Ω n → Ω (n+1) → ℝ) (p : ℕ → ℝ) {B θ : ℝ}
    (hB : 0 ≤ B) (hθ : |θ| * (2*B) ≤ 1)
    (hinit : ∀ ω, S 0 ω = 0)
    (hrec : ∀ n ω ω', (D.step n ω).weight ω' ≠ 0 → S (n+1) ω'-S n ω =
      X n ω ω'-(D.step n ω).expect (X n ω))
    (hX : ∀ n ω ω', |X n ω ω'| ≤ B)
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
      exact (D.step i ω).expect_exp_centered_le_of_rare hB (hX i ω) (hp i ω) hθ) n
  simpa only [← Finset.mul_sum] using h

end FiniteChain
end SingleSpectrum
