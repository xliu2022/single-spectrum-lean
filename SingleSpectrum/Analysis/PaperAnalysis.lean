/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.IntervalFromSequence
public import SingleSpectrum.Analysis.FivePartReduction
public import SingleSpectrum.Analysis.Sequence

/-! # The analytic conclusion for the actual five-part operation

The hypotheses in this file are explicit interfaces to the combinatorial
construction.  In particular, no assertion that a Turán spectrum satisfies
those hypotheses is made or postulated here.
-/

@[expose] public section

namespace SingleSpectrum
open Set Filter
open scoped Topology

/-- Closure under the actual five-variable variational operation of the paper. -/
def ClosedUnderFivePart (K : Set ℝ) : Prop :=
  ∀ a : Fin 5 → ℝ, (∀ i, a i ∈ K) → fivePart a ∈ K

theorem ClosedUnderFivePart.reducedInvariant {K : Set ℝ}
    (h : ClosedUnderFivePart K) : ClosedSetReducedInvariant K := by
  intro a ha t ht haRange _
  rw [← fivePartMap_eq_reducedFivePart haRange.1]
  apply h
  intro i
  fin_cases i <;> simp [fourEqualInputs, ha, ht]

/-- Proposition 6.4 with the unreduced five-part operation as its hypothesis. -/
theorem closed_set_interval_of_fivePart
    {K : Set ℝ} {a : ℕ → ℝ}
    (hK : IsClosed K) (hmem : ∀ n, a n ∈ K)
    (hdecr : StrictAnti a) (hlim : Tendsto a atTop (𝓝 (4 / 9)))
    (hspacing : Tendsto (fun n => (a (n + 1) - 4 / 9) / (a n - 4 / 9))
      atTop (𝓝 1))
    (hinvariant : ClosedUnderFivePart K) :
    ∃ ε : ℝ, 0 < ε ∧ Icc intervalEndpoint (intervalEndpoint + ε) ⊆ K ∧
      intervalEndpoint + ε < 1 / 2 :=
  closed_set_interval_of_reducedFivePart hK hmem hdecr hlim hspacing
    hinvariant.reducedInvariant

/-- The explicit cubic error from Section 4 supplies both strict decrease and
the spacing hypothesis. Membership and the error estimate need hold only
eventually; the proof discards a finite initial segment. -/
theorem closed_set_interval_of_cubic_approximation
    {K : Set ℝ} {a : ℕ → ℝ} {A C : ℝ}
    (hK : IsClosed K) (hmem : ∀ᶠ n in atTop, a n ∈ K)
    (hA : 0 < A)
    (herror : ∀ᶠ n : ℕ in atTop,
      A / ((n : ℝ) + 1) ≤ a n - 4 / 9 ∧
      a n - 4 / 9 ≤ A / ((n : ℝ) + 1) + C / ((n : ℝ) + 1) ^ 3)
    (hinvariant : ClosedUnderFivePart K) :
    ∃ ε : ℝ, 0 < ε ∧ Icc intervalEndpoint (intervalEndpoint + ε) ⊆ K ∧
      intervalEndpoint + ε < 1 / 2 := by
  have hdecr := cubic_error_eventually_strict_decrease hA herror
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmem.and hdecr)
  let b : ℕ → ℝ := fun n => a (n + N)
  apply closed_set_interval_of_fivePart (a := b) hK
  · intro n
    exact (hN (n + N) (by omega)).1
  · apply strictAnti_nat_of_succ_lt
    intro n
    simpa only [b, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (hN (n + N) (by omega)).2
  · exact (cubic_error_tendsto herror).comp (tendsto_add_atTop_nat N)
  · simpa only [b, Function.comp_def, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      (cubic_error_spacing hA.ne' herror).comp (tendsto_add_atTop_nat N)
  · exact hinvariant

end SingleSpectrum
