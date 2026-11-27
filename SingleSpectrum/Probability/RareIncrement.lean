/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteLaw
public import Mathlib.Analysis.Complex.Exponential

/-!
# Exponential moments of rare bounded increments

These are finite-sum versions of the one-step estimates underlying a
Bernstein/Freedman argument. They retain the small probability of a change,
rather than discarding it in a bound based only on the absolute jump size.
The adaptive composition theorem is an exact finite-kernel calculation.
-/

@[expose] public section

namespace SingleSpectrum.FiniteLaw

open scoped BigOperators

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

theorem expect_centered (μ : FiniteLaw Ω) (X : Ω → ℝ) :
    μ.expect (fun ω => X ω - μ.expect X) = 0 := by
  rw [μ.expect_sub,μ.expect_const]
  ring

theorem expect_centered_sq (μ : FiniteLaw Ω) (X : Ω → ℝ) :
    μ.expect (fun ω => (X ω - μ.expect X)^2) =
      μ.expect (fun ω => X ω^2) - (μ.expect X)^2 := by
  have hfun : (fun ω => (X ω - μ.expect X)^2) =
      (fun ω => (X ω)^2 - (2*μ.expect X)*X ω + (μ.expect X)^2) := by
    funext ω
    ring
  rw [hfun,μ.expect_add,μ.expect_sub,μ.expect_const_mul,μ.expect_const]
  ring

theorem expect_centered_sq_le (μ : FiniteLaw Ω) (X : Ω → ℝ) :
    μ.expect (fun ω => (X ω - μ.expect X)^2) ≤ μ.expect (fun ω => X ω^2) := by
  rw [μ.expect_centered_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem abs_expect_le (μ : FiniteLaw Ω) {X : Ω → ℝ} {B : ℝ}
    (hX : ∀ ω, |X ω| ≤ B) : |μ.expect X| ≤ B := by
  apply abs_le.mpr
  constructor
  · have h := μ.expect_mono (fun ω => (abs_le.mp (hX ω)).1)
    simpa only [μ.expect_const] using h
  · have h := μ.expect_mono (fun ω => (abs_le.mp (hX ω)).2)
    simpa only [μ.expect_const] using h

theorem abs_centered_le (μ : FiniteLaw Ω) {X : Ω → ℝ} {B : ℝ}
    (hX : ∀ ω, |X ω| ≤ B) (ω : Ω) : |X ω - μ.expect X| ≤ 2*B := by
  have h := abs_sub_le (X ω) 0 (μ.expect X)
  simp only [sub_zero,zero_sub,abs_neg] at h
  have hm := μ.abs_expect_le hX
  linarith [hX ω]

/-- A bounded increment has second moment proportional to the probability
that it is nonzero. -/
theorem expect_sq_le_probability_nonzero (μ : FiniteLaw Ω) {X : Ω → ℝ} {B p : ℝ}
    (hB : 0 ≤ B) (hX : ∀ ω, |X ω| ≤ B)
    (hp : μ.event (fun ω => X ω ≠ 0) ≤ p) :
    μ.expect (fun ω => X ω^2) ≤ B^2*p := by
  classical
  have hpoint (ω : Ω) : X ω^2 ≤ (if X ω ≠ 0 then (1:ℝ) else 0)*B^2 := by
    by_cases hω : X ω = 0
    · simp [hω]
    · have hs : X ω^2 ≤ B^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg hB] using hX ω)
      simpa only [ite_eq_left hω,one_mul] using hs
  have h := μ.expect_mono hpoint
  rw [μ.expect_mul_const,μ.expect_indicator] at h
  exact h.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp (sq_nonneg B))

/-- A centered variable with controlled second moment has a quadratic
exponential-moment estimate whenever `|θX|≤1`. -/
theorem expect_exp_le_of_centered (μ : FiniteLaw Ω) {X : Ω → ℝ} {θ v : ℝ}
    (hmean : μ.expect X = 0) (hsmall : ∀ ω, |θ*X ω| ≤ 1)
    (hsecond : μ.expect (fun ω => X ω^2) ≤ v) :
    μ.expect (fun ω => Real.exp (θ*X ω)) ≤ Real.exp (θ^2*v) := by
  have hpoint (ω : Ω) : Real.exp (θ*X ω) ≤ 1 + θ*X ω + θ^2*(X ω)^2 := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hsmall ω))).2
    nlinarith
  have h := μ.expect_mono hpoint
  rw [μ.expect_add,μ.expect_add,μ.expect_const,μ.expect_const_mul,
    μ.expect_const_mul,hmean,mul_zero,add_zero] at h
  have hs := mul_le_mul_of_nonneg_left hsecond (sq_nonneg θ)
  have he := Real.add_one_le_exp (θ^2*v)
  linarith

/-- The rare-increment estimate used in a finite triangle-removal process.
For example, a jump of size at most two occurring with probability `C/N`
gives a centered mgf bounded by `exp(4*C*θ²/N)`. -/
theorem expect_exp_centered_le_of_rare (μ : FiniteLaw Ω) {X : Ω → ℝ} {B p θ : ℝ}
    (hB : 0 ≤ B) (hX : ∀ ω, |X ω| ≤ B)
    (hp : μ.event (fun ω => X ω ≠ 0) ≤ p) (hθ : |θ| * (2*B) ≤ 1) :
    μ.expect (fun ω => Real.exp (θ*(X ω - μ.expect X))) ≤ Real.exp (θ^2*(B^2*p)) := by
  apply μ.expect_exp_le_of_centered (μ.expect_centered X)
  · intro ω
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (μ.abs_centered_le hX ω) (abs_nonneg θ)).trans hθ
  · exact (μ.expect_centered_sq_le X).trans (μ.expect_sq_le_probability_nonzero hB hX hp)

/-- Multiplication of exponential-moment bounds through one adaptive finite
step. Independence is not assumed. -/
theorem chain_expect_exp_add_le (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω')
    (X : Ω → ℝ) (Y : Ω × Ω' → ℝ) {a b : ℝ}
    (hX : μ.expect (fun ω => Real.exp (X ω)) ≤ a)
    (hY : ∀ ω, (ν ω).expect (fun v => Real.exp (Y (ω,v))) ≤ b)
    (hb : 0 ≤ b) :
    (μ.chain ν).expect (fun ω => Real.exp (X ω.1 + Y ω)) ≤ a*b := by
  rw [μ.chain_expect]
  have heq : μ.expect (fun ω => (ν ω).expect (fun v => Real.exp (X ω + Y (ω,v)))) =
      μ.expect (fun ω => Real.exp (X ω)*(ν ω).expect (fun v => Real.exp (Y (ω,v)))) := by
    congr 1
    funext ω
    simp only [Real.exp_add,(ν ω).expect_const_mul]
  rw [heq]
  calc
    _ ≤ μ.expect (fun ω => Real.exp (X ω)*b) :=
      μ.expect_mono (fun ω => mul_le_mul_of_nonneg_left (hY ω) (Real.exp_pos _).le)
    _ = μ.expect (fun ω => Real.exp (X ω))*b := μ.expect_mul_const _ _
    _ ≤ a*b := mul_le_mul_of_nonneg_right hX hb

/-- Finite exponential Markov inequality. -/
theorem event_ge_le_exp_mul_expect (μ : FiniteLaw Ω) (X : Ω → ℝ) {θ a : ℝ}
    (hθ : 0 ≤ θ) :
    μ.event (fun ω => a ≤ X ω) ≤
      Real.exp (-θ*a) * μ.expect (fun ω => Real.exp (θ*X ω)) := by
  classical
  have hpoint (ω : Ω) : (if a ≤ X ω then (1:ℝ) else 0)*Real.exp (θ*a) ≤
      Real.exp (θ*X ω) := by
    by_cases hω : a ≤ X ω
    · simp only [hω,ite_true,one_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
    · simp only [hω,ite_false,zero_mul]
      exact (Real.exp_pos _).le
  have h := μ.expect_mono hpoint
  rw [μ.expect_mul_const,μ.expect_indicator] at h
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (-θ*a)).le
  have he : Real.exp (θ*a)*Real.exp (-θ*a) = 1 := by
    rw [← Real.exp_add]
    rw [show θ*a + -θ*a = 0 by ring,Real.exp_zero]
  calc
    μ.event (fun ω => a ≤ X ω) =
        (μ.event (fun ω => a ≤ X ω)*Real.exp (θ*a))*Real.exp (-θ*a) := by
      rw [mul_assoc,he,mul_one]
    _ ≤ μ.expect (fun ω => Real.exp (θ*X ω))*Real.exp (-θ*a) := hm
    _ = _ := mul_comm _ _

end SingleSpectrum.FiniteLaw
