module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence
public import SingleSpectrum.CommonTactics

/-!
# Iteration up to a first fixed point

This file formalizes the iteration and overlap steps used in Proposition 6.4 of
Chen--Liu, *Intervals in the closure of the single-hypergraph Turán spectrum*.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SingleSpectrum

/-- A continuous increasing map whose first fixed point on `[c,b]` is `b`.
Strict increase of the map itself is unnecessary: monotonicity suffices. -/
structure FirstFixedPointIterationData (c b : ℝ) (f : ℝ → ℝ) : Prop where
  start_lt : c < b
  continuous : ContinuousOn f (Icc c b)
  monotone : MonotoneOn f (Icc c b)
  fixed : f b = b
  moves_right : ∀ ⦃t⦄, t ∈ Ico c b → t < f t

theorem FirstFixedPointIterationData.self_le
    {c b : ℝ} {f : ℝ → ℝ} (h : FirstFixedPointIterationData c b f)
    {x : ℝ} (hx : x ∈ Icc c b) : x ≤ f x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact (h.moves_right ⟨hx.1, hlt⟩).le
  · exact h.fixed.ge

theorem FirstFixedPointIterationData.mapsTo
    {c b : ℝ} {f : ℝ → ℝ} (h : FirstFixedPointIterationData c b f) :
    MapsTo f (Icc c b) (Icc c b) := by
  intro x hx
  refine ⟨hx.1.trans (h.self_le hx), ?_⟩
  have hxb := h.monotone hx ⟨h.start_lt.le, le_rfl⟩ hx.2
  simpa only [h.fixed] using hxb

theorem FirstFixedPointIterationData.iterate_mem
    {c b : ℝ} {f : ℝ → ℝ} (h : FirstFixedPointIterationData c b f) (n : ℕ) :
    f^[n] c ∈ Icc c b :=
  h.mapsTo.iterate n ⟨le_rfl, h.start_lt.le⟩

theorem FirstFixedPointIterationData.iterate_monotone
    {c b : ℝ} {f : ℝ → ℝ} (h : FirstFixedPointIterationData c b f) :
    Monotone (fun n : ℕ => f^[n] c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact h.self_le (h.iterate_mem n)

/-- Iteration from `c` converges to the first fixed point `b`. -/
theorem FirstFixedPointIterationData.tendsto_iterate
    {c b : ℝ} {f : ℝ → ℝ} (h : FirstFixedPointIterationData c b f) :
    Tendsto (fun n : ℕ => f^[n] c) atTop (𝓝 b) := by
  let L := ⨆ n : ℕ, f^[n] c
  have hbdd : BddAbove (range (fun n : ℕ => f^[n] c)) := by
    refine ⟨b, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (h.iterate_mem n).2
  have hlim : Tendsto (fun n : ℕ => f^[n] c) atTop (𝓝 L) :=
    tendsto_atTop_ciSup h.iterate_monotone hbdd
  have hL : L ∈ Icc c b := isClosed_Icc.mem_of_tendsto hlim
    (Filter.Eventually.of_forall h.iterate_mem)
  have hlimWithin : Tendsto (fun n : ℕ => f^[n] c) atTop (𝓝[Icc c b] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall h.iterate_mem⟩
  have hfL : Tendsto (fun n : ℕ => f (f^[n] c)) atTop (𝓝 (f L)) :=
    (h.continuous L hL).tendsto.comp hlimWithin
  have hshift : Tendsto (fun n : ℕ => f (f^[n] c)) atTop (𝓝 L) := by
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hlim.comp (tendsto_add_atTop_nat 1)
  have hLf : f L = L := tendsto_nhds_unique hfL hshift
  have hLb : L = b := by
    apply le_antisymm hL.2
    by_contra hnot
    have hlt : L < b := lt_of_not_ge hnot
    have hm := h.moves_right ⟨hL.1, hlt⟩
    rw [hLf] at hm
    exact lt_irrefl L hm
  simpa only [hLb] using hlim

/-- A closed set invariant under iteration contains the first fixed point.
The endpoint membership is proved from the actual iterates, not assumed. -/
theorem FirstFixedPointIterationData.fixed_mem_of_invariant_closed
    {K : Set ℝ} {c b : ℝ} {f : ℝ → ℝ}
    (h : FirstFixedPointIterationData c b f) (hK : IsClosed K) (hc : c ∈ K)
    (hinvariant : ∀ ⦃x⦄, x ∈ Icc c b → x ∈ K → f x ∈ K) : b ∈ K := by
  have horbit (n : ℕ) : f^[n] c ∈ K := by
    induction n with
    | zero => simpa using hc
    | succ n hn =>
      rw [Function.iterate_succ_apply']
      exact hinvariant (h.iterate_mem n) hn
  exact hK.mem_of_tendsto h.tendsto_iterate (Filter.Eventually.of_forall horbit)

/-- The excess-ratio condition and the lower slope `1/125` eventually give the
covering inequality needed by the gap-filling theorem.  All hypotheses may hold
only eventually, as they do after discarding an initial segment in the paper. -/
theorem eventually_overlap_of_excess_ratio
    {ρ : ℝ} {b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hpos : ∀ᶠ j in atTop, ρ < b j)
    (hratio : Tendsto (fun j => (b (j + 1) - ρ) / (b j - ρ)) atTop (𝓝 1))
    (hfixed : ∀ᶠ j in atTop, f j (b j) = b j)
    (hslope : ∀ᶠ j in atTop, (b j - ρ) / 125 ≤ f j (b j) - f j ρ) :
    ∀ᶠ j in atTop, f j ρ ≤ b (j + 1) := by
  have hnear : ∀ᶠ j in atTop,
      (124 / 125 : ℝ) < (b (j + 1) - ρ) / (b j - ρ) :=
    hratio.eventually_const_lt (by norm_num)
  filter_upwards [hpos, hnear, hfixed, hslope] with j hj hratioj hfixedj hslopej
  have hmul := (lt_div_iff₀ (sub_pos.mpr hj)).mp hratioj
  rw [hfixedj] at hslopej
  linarith

end SingleSpectrum
