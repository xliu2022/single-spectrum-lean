/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.PolynomialBounds
public import SingleSpectrum.Analysis.Iteration
public import SingleSpectrum.Analysis.GapFilling

/-!
# The complete real-analysis implication of Proposition 6.4

The theorem is stated for a closed set of real numbers invariant under the
explicit reduced five-part operation.  In the hypergraph application, the
closed set will be the closure of the single-hypergraph Turán spectrum, and
invariance will follow from Theorem 1.5 and the optimization reduction.

All analytic ingredients, including fixed-point membership, spacing transfer,
discarding finite initial segments, and gap filling, are proved here.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SingleSpectrum

theorem reducedFivePart_firstFixedPointData {a : ℝ}
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a < 1 / 2) :
    FirstFixedPointIterationData (4 / 9) (fixedPoint a) (reducedFivePart a) where
  start_lt := ha0.trans_lt (lt_fixedPoint (by linarith) ha1)
  continuous := (continuous_reducedFivePart a).continuousOn
  monotone := (monotone_reducedFivePart a).monotoneOn _
  fixed := reducedFivePart_eq_self (by linarith) ha1 (fixedPoint_pos a) le_rfl
  moves_right := by
    intro t ht
    exact (reducedFivePart_gt_self_iff (by linarith) ha1 (by linarith [ht.1])).mpr ht.2

/-- The parameter restrictions are exactly those needed for the variational
reduction, so invariance outside the relevant range is not assumed. -/
def ClosedSetReducedInvariant (K : Set ℝ) : Prop :=
  ∀ a ∈ K, ∀ t ∈ K,
    a ∈ Ico ((4 : ℝ) / 9) (1 / 2) → t ∈ Ico ((4 : ℝ) / 9) 1 →
      reducedFivePart a t ∈ K

theorem fixedPoint_mem_of_reduced_invariant {K : Set ℝ} {a : ℝ}
    (hK : IsClosed K) (hbase : (4 : ℝ) / 9 ∈ K)
    (hinvariant : ClosedSetReducedInvariant K) (haK : a ∈ K)
    (ha0 : (4 : ℝ) / 9 ≤ a) (ha1 : a < 1 / 2) : fixedPoint a ∈ K := by
  apply (reducedFivePart_firstFixedPointData ha0 ha1).fixed_mem_of_invariant_closed hK hbase
  intro t ht htK
  apply hinvariant a haK t htK ⟨ha0, ha1⟩
  exact ⟨ht.1, ht.2.trans_lt ((fixedPoint_lt_half ha1).trans (by norm_num))⟩

private theorem closed_set_interval_of_reducedFivePart_small
    {K : Set ℝ} {a : ℕ → ℝ}
    (hK : IsClosed K) (hmem : ∀ n, a n ∈ K)
    (hdecr : StrictAnti a) (hlim : Tendsto a atTop (𝓝 (4 / 9)))
    (ha0 : ∀ n, (4 : ℝ) / 9 < a n)
    (ha1 : ∀ n, a n ≤ 4 / 9 + 1 / 1000000)
    (hspacing : Tendsto (fun n => (a (n + 1) - 4 / 9) / (a n - 4 / 9))
      atTop (𝓝 1))
    (hinvariant : ClosedSetReducedInvariant K) :
    ∃ ε : ℝ, 0 < ε ∧ Icc intervalEndpoint (intervalEndpoint + ε) ⊆ K ∧
      intervalEndpoint + ε < 1 / 2 := by
  have hahalf (n : ℕ) : a n < 1 / 2 := by linarith [ha1 n]
  have ha12 (n : ℕ) : a n < 12 := by linarith [ha1 n]
  have hbase : (4 : ℝ) / 9 ∈ K :=
    hK.mem_of_tendsto hlim (Eventually.of_forall hmem)
  have hRmem (n : ℕ) : fixedPoint (a n) ∈ K :=
    fixedPoint_mem_of_reduced_invariant hK hbase hinvariant (hmem n) (ha0 n).le (hahalf n)
  have hRpos (n : ℕ) : intervalEndpoint < fixedPoint (a n) :=
    fixedPoint_gt_endpoint (ha0 n) (ha12 n)
  have hRdecr : StrictAnti (fun n => fixedPoint (a n)) := by
    intro i j hij
    exact strictMonoOn_fixedPoint (ha12 j) (ha12 i) (hdecr hij)
  have hRlim : Tendsto (fun n => fixedPoint (a n)) atTop (𝓝 intervalEndpoint) := by
    simpa only [Function.comp_def, fixedPoint_base] using
      (continuous_fixedPoint.tendsto (4 / 9)).comp hlim
  have hRspacing := tendsto_fixedPoint_spacing ha0 ha12 hlim hspacing
  have hfixed (n : ℕ) : reducedFivePart (a n) (fixedPoint (a n)) = fixedPoint (a n) :=
    reducedFivePart_eq_self (by linarith [ha0 n]) (hahalf n) (fixedPoint_pos _) le_rfl
  have hlower (n : ℕ) :
      (fixedPoint (a n) - intervalEndpoint) / 125 ≤
        reducedFivePart (a n) (fixedPoint (a n)) - reducedFivePart (a n) intervalEndpoint :=
    (reducedFivePart_slope_bounds (ha0 n).le (ha1 n) le_rfl (hRpos n) le_rfl).1
  have hoverlap : ∀ᶠ n in atTop,
      reducedFivePart (a n) intervalEndpoint ≤ fixedPoint (a (n + 1)) :=
    eventually_overlap_of_excess_ratio (Eventually.of_forall hRpos) hRspacing
      (Eventually.of_forall hfixed) (Eventually.of_forall hlower)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hoverlap
  let b : ℕ → ℝ := fun n => fixedPoint (a (n + N))
  let f : ℕ → ℝ → ℝ := fun n => reducedFivePart (a (n + N))
  have hdata : IntervalGapFillingData K intervalEndpoint b f := {
    closed := hK
    decreasing := by
      intro i j hij
      exact hRdecr (Nat.add_lt_add_right hij N)
    tendsto := by
      simpa only [Function.comp_def] using hRlim.comp (tendsto_add_atTop_nat N)
    endpoints_mem := fun n => hRmem (n + N)
    continuous := fun n => (continuous_reducedFivePart (a (n + N))).continuousOn
    increasing := by
      intro n s hs t ht hst
      have h := (reducedFivePart_slope_bounds (ha0 (n + N)).le (ha1 (n + N))
        hs.1 hst ht.2).1
      dsimp [f]
      linarith
    fixed := fun n => hfixed (n + N)
    covers := by
      intro n
      simpa only [b, f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hN (n + N) (by omega)
    invariant := by
      intro n t ht htK
      apply hinvariant (a (n + N)) (hmem (n + N)) t htK
        ⟨(ha0 (n + N)).le, hahalf (n + N)⟩
      refine ⟨intervalEndpoint_gt_base.le.trans ht.1, ?_⟩
      exact ht.2.trans_lt ((fixedPoint_lt_half (hahalf (n + N))).trans (by norm_num))
    slope := by
      intro n s t hs ht hst
      exact (reducedFivePart_slope_bounds (ha0 (n + N)).le (ha1 (n + N))
        hs.1 hst ht.2).2 }
  refine ⟨b 0 - intervalEndpoint, sub_pos.mpr (hRpos (0 + N)), ?_, ?_⟩
  · simpa only [add_sub_cancel] using intervalGapFillingData_interval_subset hdata
  · simpa only [add_sub_cancel] using fixedPoint_lt_half (hahalf (0 + N))

/-- Proposition 6.4 for an abstract closed set and the explicit reduced
five-part operation.  The initial sequence is only assumed strictly decreasing
to `4/9`, with successive excesses of ratio tending to one; every eventual
restriction and every fixed-point membership is derived. -/
theorem closed_set_interval_of_reducedFivePart
    {K : Set ℝ} {a : ℕ → ℝ}
    (hK : IsClosed K) (hmem : ∀ n, a n ∈ K)
    (hdecr : StrictAnti a) (hlim : Tendsto a atTop (𝓝 (4 / 9)))
    (hspacing : Tendsto (fun n => (a (n + 1) - 4 / 9) / (a n - 4 / 9))
      atTop (𝓝 1))
    (hinvariant : ClosedSetReducedInvariant K) :
    ∃ ε : ℝ, 0 < ε ∧ Icc intervalEndpoint (intervalEndpoint + ε) ⊆ K ∧
      intervalEndpoint + ε < 1 / 2 := by
  have ha0 (n : ℕ) : (4 : ℝ) / 9 < a n :=
    (hdecr.antitone.le_of_tendsto hlim (n + 1)).trans_lt
      (hdecr (Nat.lt_succ_self n))
  have hsmall : ∀ᶠ n in atTop, a n < (4 : ℝ) / 9 + 1 / 1000000 :=
    hlim.eventually_lt_const (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  let a' : ℕ → ℝ := fun n => a (n + N)
  apply closed_set_interval_of_reducedFivePart_small (a := a') hK
    (fun n => hmem (n + N))
  · intro i j hij
    exact hdecr (Nat.add_lt_add_right hij N)
  · exact hlim.comp (tendsto_add_atTop_nat N)
  · exact fun n => ha0 (n + N)
  · exact fun n => (hN (n + N) (by omega)).le
  · simpa only [a', Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hspacing.comp (tendsto_add_atTop_nat N)
  · exact hinvariant

end SingleSpectrum
