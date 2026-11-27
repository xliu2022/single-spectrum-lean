/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.UniformShadow
public import SingleSpectrum.Lagrangian.Basic

/-! # Lagrangians do not decrease under uniform shadows

The proof uses the exact sum-of-links polynomial identity and induction on
the change in uniformity. It establishes the shadow comparison used in
Section 7.1 without a separate counting or sampling hypothesis.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem polynomial_le_uniformShadow_mul_sum_pow (s k : ℕ) (H : RGraph (s + k) V)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (H.uniformShadow s).polynomial x * (∑ v, x v) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmass : 0 ≤ ∑ v, x v := Finset.sum_nonneg (fun v _ => hx v)
    rw [H.polynomial_eq_sum_links]
    calc
      _ ≤ ∑ v, x v * ((H.uniformShadow s).polynomial x * (∑ w, x w) ^ k) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (hx v)
        exact (ih (H.linkAt v)).trans
          (mul_le_mul_of_nonneg_right
            (polynomial_mono (uniformShadow_linkAt_subset H v s) hx) (pow_nonneg hmass k))
      _ = (H.uniformShadow s).polynomial x * (∑ v, x v) ^ (k + 1) := by
        rw [← Finset.sum_mul, pow_succ]
        ring

theorem polynomial_le_uniformShadow {r s : ℕ} (H : RGraph r V) (hs : s ≤ r)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    H.polynomial x ≤ (H.uniformShadow s).polynomial x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  simpa [hx.2] using polynomial_le_uniformShadow_mul_sum_pow s k H hx.1

theorem lagrangian_le_uniformShadow {r s : ℕ} (H : RGraph r V) (hs : s ≤ r) :
    H.lagrangian ≤ (H.uniformShadow s).lagrangian := by
  cases isEmpty_or_nonempty V
  · simp
  · apply H.lagrangian_le
    intro x hx
    exact (polynomial_le_uniformShadow H hs hx).trans
      ((H.uniformShadow s).polynomial_le_lagrangian hx)

/-- The three-uniform shadow bound used in the factor-removal step of Section 7.1. -/
theorem lagrangian_le_threeShadow {r : ℕ} (H : RGraph r V) (hr : 3 ≤ r) :
    H.lagrangian ≤ (H.uniformShadow 3).lagrangian := lagrangian_le_uniformShadow H hr

end SingleSpectrum.RGraph
