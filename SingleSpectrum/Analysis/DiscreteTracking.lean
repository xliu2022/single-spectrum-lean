/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Basic.Real.Basic
public import SingleSpectrum.CommonTactics
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete error tracking

These deterministic estimates turn a bound on the accumulated centered
noise and a Lipschitz drift-error bound into a uniform tracking estimate.
They do not assert that a random graph has the required drift or that a
quasirandom stopping condition is preserved; those are separate obligations.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

private theorem discrete_geometric_identity (a b : ℝ) (n : ℕ) :
    a+b*(∑ i ∈ Finset.range n, a*(1+b)^i) = a*(1+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ]
    nlinarith

/-- Finite discrete Gronwall, with no differentiability or limiting argument. -/
theorem discrete_gronwall {x : ℕ → ℝ} {a b : ℝ} {T : ℕ}
    (hb : 0 ≤ b)
    (h : ∀ n, n ≤ T → x n ≤ a+b*∑ i ∈ Finset.range n, x i) :
    ∀ n, n ≤ T → x n ≤ a*(1+b)^n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    calc
      x n ≤ a+b*∑ i ∈ Finset.range n, x i := h n hn
      _ ≤ a+b*∑ i ∈ Finset.range n, a*(1+b)^i := by
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ hb
        apply Finset.sum_le_sum
        intro i hi
        have hin := Finset.mem_range.mp hi
        exact ih i hin (hin.le.trans hn)
      _ = _ := discrete_geometric_identity a b n

theorem discrete_gronwall_exp {x : ℕ → ℝ} {a b : ℝ} {T : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ n, n ≤ T → x n ≤ a+b*∑ i ∈ Finset.range n, x i)
    (n : ℕ) (hn : n ≤ T) : x n ≤ a*Real.exp ((n : ℝ)*b) := by
  apply (discrete_gronwall hb h n hn).trans
  apply mul_le_mul_of_nonneg_left _ ha
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by linarith)
  simpa only [add_comm] using Real.add_one_le_exp b

noncomputable def finiteErrorMax {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |f i|)

theorem abs_le_finiteErrorMax {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (i : I) : |f i| ≤ finiteErrorMax f :=
  Finset.le_sup' (fun i => |f i|) (Finset.mem_univ i)

theorem finiteErrorMax_nonneg {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) : 0 ≤ finiteErrorMax f := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (abs_nonneg (f i)).trans (abs_le_finiteErrorMax f i)

theorem finiteErrorMax_le {I : Type*} [Fintype I] [Nonempty I]
    {f : I → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) : finiteErrorMax f ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

/-- Track a finite family of errors from a noise decomposition. The
`drift` input is the difference between the conditional mean increment
and the chosen deterministic target increment. -/
theorem finite_system_tracking {I : Type*} [Fintype I] [Nonempty I]
    (f noise drift : ℕ → I → ℝ) {A M b : ℝ} {T : ℕ}
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hinitial : ∀ i, |f 0 i| ≤ A)
    (hnoise : ∀ n, n ≤ T → ∀ i, |noise n i| ≤ M)
    (hdecomp : ∀ n, n ≤ T → ∀ i,
      f n i = f 0 i+noise n i+∑ j ∈ Finset.range n, drift j i)
    (hdrift : ∀ j, j < T → ∀ i,
      |drift j i| ≤ b*(finiteErrorMax (f j)+1))
    (n : ℕ) (hn : n ≤ T) (i : I) :
    |f n i| ≤ (A+M+b*(T : ℝ))*Real.exp ((n : ℝ)*b) := by
  have hrec : ∀ n, n ≤ T → finiteErrorMax (f n) ≤
      (A+M+b*(T : ℝ))+b*∑ j ∈ Finset.range n, finiteErrorMax (f j) := by
    intro m hm
    apply finiteErrorMax_le
    intro k
    have hsum : (∑ j ∈ Finset.range m, |drift j k|) ≤
        b*((∑ j ∈ Finset.range m, finiteErrorMax (f j))+(m : ℝ)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range m, b*(finiteErrorMax (f j)+1) := by
          apply Finset.sum_le_sum
          intro j hj
          exact hdrift j ((Finset.mem_range.mp hj).trans_le hm) k
        _ = _ := by
          rw [← Finset.mul_sum,Finset.sum_add_distrib]
          simp
    have htri := abs_add_le (f 0 k+noise m k) (∑ j ∈ Finset.range m, drift j k)
    have htri₀ := abs_add_le (f 0 k) (noise m k)
    have hsumabs := Finset.abs_sum_le_sum_abs (fun j => drift j k) (Finset.range m)
    have hm' : (m : ℝ) ≤ T := by exact_mod_cast hm
    have hbm := mul_le_mul_of_nonneg_left hm' hb
    rw [hdecomp m hm k]
    linarith [hinitial k,hnoise m hm k]
  exact (abs_le_finiteErrorMax (f n) i).trans
    (discrete_gronwall_exp (by positivity) hb hrec n hn)

end SingleSpectrum
