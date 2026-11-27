/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite quadratic kernels

A positive semidefinite kernel remains nonnegative when evaluated on two
independent samples with the same weights and the same feature map. The
statement uses finite sums and also applies to Gram matrices with rational
or integer entries after casting them to the reals.
-/

@[expose] public section

namespace SingleSpectrum
open scoped BigOperators Classical

variable {F E D : Type*} [Fintype F] [Fintype E] [Fintype D]

/-- Nonnegativity of the quadratic form associated with a finite real kernel.
Symmetry is unnecessary for the averaging lemmas below. -/
def QuadraticNonnegative (Q : F → F → ℝ) : Prop :=
  ∀ z : F → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j * Q i j

private theorem sum_weighted_feature (w : E → ℝ) (feature : E → F) (g : F → ℝ) :
    (∑ i, (∑ a with feature a = i, w a) * g i) = ∑ a, w a * g (feature a) := by
  classical
  calc
    _ = ∑ i, ∑ a with feature a = i, w a * g i := by
      simp only [Finset.sum_mul]
    _ = ∑ i, ∑ a with feature a = i, w a * g (feature a) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ feature _

/-- Grouping the sample weights by their feature turns an independent-pair
average into the quadratic form of the feature distribution. -/
theorem QuadraticNonnegative.independent_samples {Q : F → F → ℝ}
    (hQ : QuadraticNonnegative Q) (w : E → ℝ) (feature : E → F) :
    0 ≤ ∑ a, ∑ b, w a * w b * Q (feature a) (feature b) := by
  classical
  let z : F → ℝ := fun i => ∑ a with feature a = i, w a
  have heq : (∑ i, ∑ j, z i * z j * Q i j) =
      ∑ a, ∑ b, w a * w b * Q (feature a) (feature b) := by
    calc
      _ = ∑ i, z i * ∑ j, z j * Q i j := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a, w a * ∑ j, z j * Q (feature a) j :=
        sum_weighted_feature w feature _
      _ = ∑ a, w a * ∑ b, w b * Q (feature a) (feature b) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show (∑ j, z j * Q (feature a) j) =
          ∑ b, w b * Q (feature a) (feature b) from sum_weighted_feature w feature _]
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  exact heq ▸ hQ z

/-- A finite Gram kernel is positive semidefinite. This is the only algebraic
fact needed to turn an exact Gram factorization into a sampling certificate. -/
theorem quadraticNonnegative_gram (B : D → F → ℝ) :
    QuadraticNonnegative (fun i j => ∑ d, B d i * B d j) := by
  intro z
  have heq : (∑ i, ∑ j, z i * z j * ∑ d, B d i * B d j) =
      ∑ d, (∑ i, z i * B d i) ^ 2 := by
    simp only [Finset.mul_sum]
    calc
      (∑ i, ∑ j, ∑ d, z i * z j * (B d i * B d j)) =
          ∑ i, ∑ d, ∑ j, z i * z j * (B d i * B d j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ d, ∑ i, ∑ j, z i * z j * (B d i * B d j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d _
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [mul_left_comm, mul_comm]
  rw [heq]
  exact Finset.sum_nonneg (fun d _ => sq_nonneg _)

theorem QuadraticNonnegative.zero : QuadraticNonnegative (fun _ _ : F => (0 : ℝ)) := by
  intro z
  simp

theorem QuadraticNonnegative.add {Q R : F → F → ℝ}
    (hQ : QuadraticNonnegative Q) (hR : QuadraticNonnegative R) :
    QuadraticNonnegative (fun i j => Q i j + R i j) := by
  intro z
  simpa only [mul_add, Finset.sum_add_distrib] using add_nonneg (hQ z) (hR z)

theorem QuadraticNonnegative.sum (Q : D → F → F → ℝ)
    (hQ : ∀ d, QuadraticNonnegative (Q d)) :
    QuadraticNonnegative (fun i j => ∑ d, Q d i j) := by
  intro z
  simp only [Finset.mul_sum]
  calc
    0 ≤ ∑ d, ∑ i, ∑ j, z i * z j * Q d i j :=
      Finset.sum_nonneg (fun d _ => hQ d z)
    _ = ∑ i, ∑ d, ∑ j, z i * z j * Q d i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

theorem QuadraticNonnegative.nonneg_mul {Q : F → F → ℝ}
    (hQ : QuadraticNonnegative Q) {c : ℝ} (hc : 0 ≤ c) :
    QuadraticNonnegative (fun i j => c * Q i j) := by
  intro z
  have heq : (∑ i, ∑ j, z i * z j * (c * Q i j)) =
      c * ∑ i, ∑ j, z i * z j * Q i j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_left_comm, mul_comm]
  rw [heq]
  exact mul_nonneg hc (hQ z)

/-- Exact integer Gram factorizations give real quadratic nonnegativity.
The additional natural weights allow a finite sum over root automorphisms
without introducing any division into the certificate. -/
theorem quadraticNonnegative_integer_gram (Q : F → F → ℤ)
    (B : D → E → F → ℤ) (w : D → ℕ)
    (hQ : ∀ i j, Q i j = ∑ d, ∑ e, (w d : ℤ) * B d e i * B d e j) :
    QuadraticNonnegative (fun i j => (Q i j : ℝ)) := by
  have hpiece (d : D) : QuadraticNonnegative
      (fun i j => (w d : ℝ) * ∑ e, (B d e i : ℝ) * (B d e j : ℝ)) :=
    (quadraticNonnegative_gram (fun e i => (B d e i : ℝ))).nonneg_mul (Nat.cast_nonneg _)
  have heq : (fun i j => (Q i j : ℝ)) =
      (fun i j => ∑ d, (w d : ℝ) * ∑ e, (B d e i : ℝ) * (B d e j : ℝ)) := by
    funext i j
    rw [hQ]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]
  rw [heq]
  exact QuadraticNonnegative.sum _ hpiece

end SingleSpectrum
