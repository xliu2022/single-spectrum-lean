/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import SingleSpectrum.CommonTactics

@[expose] public section

namespace SingleSpectrum
open Finset
open scoped BigOperators

/-- The quadratic elementary-symmetric identity, with unordered pairs. -/
theorem two_mul_sum_pair_products {V : Type*} [DecidableEq V]
    (s : Finset V) (x : V → ℝ) :
    2 * (∑ e ∈ s.powersetCard 2, ∏ v ∈ e, x v) =
      (∑ v ∈ s, x v) ^ 2 - ∑ v ∈ s, (x v) ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset V).card < 2)]
    simp
  | @insert a s ha ih =>
    have hnot {t : Finset V} {k : ℕ} (ht : t ∈ s.powersetCard k) : a ∉ t :=
      fun hat => ha ((Finset.mem_powersetCard.mp ht).1 hat)
    have hdis : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
      exact hnot ht (Finset.mem_insert_self _ _)
    have hinj : Set.InjOn (insert a) (s.powersetCard 1 : Set (Finset V)) := by
      intro t ht u hu h
      simpa [Finset.erase_insert (hnot ht), Finset.erase_insert (hnot hu)] using
        congrArg (fun v : Finset V => v.erase a) h
    rw [Finset.powersetCard_succ_insert ha 1, Finset.sum_union hdis,
      Finset.sum_image hinj]
    have hnew : (∑ t ∈ s.powersetCard 1, ∏ v ∈ insert a t, x v) =
        x a * ∑ v ∈ s, x v := by
      calc
        _ = ∑ t ∈ s.powersetCard 1, x a * ∏ v ∈ t, x v := by
          apply Finset.sum_congr rfl
          intro t ht
          exact Finset.prod_insert (hnot ht)
        _ = _ := by rw [← Finset.mul_sum, Finset.powersetCard_one]; simp
    rw [hnew, Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith

end SingleSpectrum
