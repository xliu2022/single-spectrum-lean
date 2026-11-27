module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneConvergence
public import SingleSpectrum.CommonTactics

/-!
# Filling an interval by invariant contractions

This file formalizes the abstract real-analysis argument behind Proposition 6.4 of
Chen--Liu, *Intervals in the closure of the single-hypergraph Turán spectrum*.
The theorem is deliberately independent of hypergraphs: all closed-set, invariance,
covering, and contraction hypotheses are explicit.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace SingleSpectrum

/-- A positive-length open interval inside `[l,r]` which avoids `K`.
The endpoints need not belong to `K`. -/
structure IntervalGap (K : Set ℝ) (l r u v : ℝ) : Prop where
  lower : l ≤ u
  nonempty : u < v
  upper : v ≤ r
  avoids : ∀ ⦃x : ℝ⦄, u < x → x < v → x ∉ K

private theorem exists_intervalGap_of_not_mem
    {K : Set ℝ} {l r x : ℝ} (hK : IsClosed K)
    (hl : l ∈ K) (hr : r ∈ K) (hx : x ∈ Icc l r) (hxK : x ∉ K) :
    ∃ u v, IntervalGap K l r u v := by
  have hlx : l < x := lt_of_le_of_ne hx.1 (by
    intro h
    exact hxK (h ▸ hl))
  have hxr : x < r := lt_of_le_of_ne hx.2 (by
    intro h
    exact hxK (h.symm ▸ hr))
  have hn : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds hxK
  rcases mem_nhds_iff_exists_Ioo_subset.mp hn with ⟨a, b, hab, hsub⟩
  refine ⟨max l a, min r b, ?_⟩
  refine ⟨le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact (max_lt_iff.mpr ⟨hlx, hab.1⟩).trans (lt_min_iff.mpr ⟨hxr, hab.2⟩)
  · intro z huz hzv
    exact hsub ⟨(le_max_right _ _).trans_lt huz, hzv.trans_le (min_le_right _ _)⟩

/-- A bounded interval has no gaps if each of its gaps can be pulled back to a
gap at least twice as long.  We use the supremum of all gap lengths; no existence
theorem for a longest complementary component is required. -/
theorem interval_subset_of_gap_expansion
    {K : Set ℝ} {l r : ℝ} (hK : IsClosed K)
    (hl : l ∈ K) (hr : r ∈ K)
    (expand : ∀ ⦃u v : ℝ⦄, IntervalGap K l r u v →
      ∃ s t, IntervalGap K l r s t ∧ 2 * (v - u) ≤ t - s) :
    Icc l r ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨u, v, huv⟩ := exists_intervalGap_of_not_mem hK hl hr hx hxK
  let lengths : Set ℝ := {d | ∃ u v, IntervalGap K l r u v ∧ d = v - u}
  have hne : lengths.Nonempty := ⟨v - u, u, v, huv, rfl⟩
  have hbdd : BddAbove lengths := by
    refine ⟨r - l, ?_⟩
    rintro d ⟨u, v, h, rfl⟩
    linarith [h.lower, h.upper]
  have hpos : 0 < sSup lengths :=
    lt_of_lt_of_le (sub_pos.mpr huv.nonempty)
      (le_csSup hbdd (show v - u ∈ lengths from ⟨u, v, huv, rfl⟩))
  have hhalf : sSup lengths / 2 < sSup lengths := by linarith
  obtain ⟨d, hd, hlarge⟩ := exists_lt_of_lt_csSup hne hhalf
  rcases hd with ⟨u, v, hgap, rfl⟩
  obtain ⟨s, t, hgap', hlong⟩ := expand hgap
  have hbound : t - s ≤ sSup lengths :=
    le_csSup hbdd ⟨s, t, hgap', rfl⟩
  linarith

/-- An interval avoiding all the terms of a sequence approaching its left
endpoint must lie between two consecutive terms.  The midpoint argument avoids
any appeal to complementary components. -/
private theorem intervalGap_in_strip
    {K : Set ℝ} {ρ u v : ℝ} {b : ℕ → ℝ}
    (hlim : Tendsto b atTop (𝓝 ρ)) (hmem : ∀ j, b j ∈ K)
    (hgap : IntervalGap K ρ (b 0) u v) :
    ∃ j, b (j + 1) ≤ u ∧ v ≤ b j := by
  classical
  let x := (u + v) / 2
  have hux : u < x := by dsimp [x]; linarith [hgap.nonempty]
  have hxv : x < v := by dsimp [x]; linarith [hgap.nonempty]
  have hρx : ρ < x := hgap.lower.trans_lt hux
  have hex : ∃ n, b n < x := (hlim.eventually_lt_const hρx).exists
  have hn : Nat.find hex ≠ 0 := by
    intro hn
    have h := Nat.find_spec hex
    rw [hn] at h
    linarith [hgap.upper]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hnext : b (j + 1) < x := by
    simpa only [hj, Nat.succ_eq_add_one] using Nat.find_spec hex
  have hprev : x ≤ b j := by
    apply le_of_not_gt
    exact Nat.find_min hex (by omega)
  refine ⟨j, ?_, ?_⟩
  · by_contra h
    exact hgap.avoids (lt_of_not_ge h) (hnext.trans hxv) (hmem (j + 1))
  · by_contra h
    exact hgap.avoids (hux.trans_le hprev) (lt_of_not_ge h) (hmem j)

/-- Explicit hypotheses for the interval-filling step in Proposition 6.4.

The maps need to preserve `K` only on their own intervals.  Their slope bound is
assumed only for pairs of points in those intervals.  There is no hidden
hypergraph or spectral assumption in this structure. -/
structure IntervalGapFillingData (K : Set ℝ) (ρ : ℝ)
    (b : ℕ → ℝ) (f : ℕ → ℝ → ℝ) : Prop where
  closed : IsClosed K
  decreasing : StrictAnti b
  tendsto : Tendsto b atTop (𝓝 ρ)
  endpoints_mem : ∀ j, b j ∈ K
  continuous : ∀ j, ContinuousOn (f j) (Icc ρ (b j))
  increasing : ∀ j, StrictMonoOn (f j) (Icc ρ (b j))
  fixed : ∀ j, f j (b j) = b j
  covers : ∀ j, f j ρ ≤ b (j + 1)
  invariant : ∀ j, ∀ ⦃x⦄, x ∈ Icc ρ (b j) → x ∈ K → f j x ∈ K
  slope : ∀ j, ∀ ⦃s t⦄, s ∈ Icc ρ (b j) → t ∈ Icc ρ (b j) → s < t →
    f j t - f j s ≤ (t - s) / 64

/-- A closed invariant set contains the entire interval from the limit of the
decreasing fixed points to the first fixed point, if the maps cover successive
strips and contract by at most `1/64`.

This is the abstract interval-filling argument from Proposition 6.4, with the
sequence already reindexed past any finite exceptional initial segment. -/
theorem intervalGapFillingData_interval_subset
    {K : Set ℝ} {ρ : ℝ} {b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IntervalGapFillingData K ρ b f) : Icc ρ (b 0) ⊆ K := by
  have hρ : ρ ∈ K := h.closed.mem_of_tendsto h.tendsto
    (Filter.Eventually.of_forall h.endpoints_mem)
  have hρb (j : ℕ) : ρ ≤ b j :=
    h.decreasing.antitone.le_of_tendsto h.tendsto j
  apply interval_subset_of_gap_expansion h.closed hρ (h.endpoints_mem 0)
  intro u v hgap
  obtain ⟨j, hju, hvj⟩ := intervalGap_in_strip h.tendsto h.endpoints_mem hgap
  have hsurj : Icc (b (j + 1)) (b j) ⊆ f j '' Icc ρ (b j) := by
    intro y hy
    apply intermediate_value_Icc (hρb j) (h.continuous j)
    exact ⟨(h.covers j).trans hy.1, by simpa only [h.fixed j] using hy.2⟩
  obtain ⟨s, hs, hfs⟩ := hsurj ⟨hju, hgap.nonempty.le.trans hvj⟩
  obtain ⟨t, ht, hft⟩ := hsurj ⟨hju.trans hgap.nonempty.le, hvj⟩
  have hst : s < t := (h.increasing j).lt_iff_lt hs ht |>.mp (by
    simpa only [hfs, hft] using hgap.nonempty)
  refine ⟨s, t, ?_, ?_⟩
  · refine ⟨hs.1, hst, ht.2.trans (h.decreasing.antitone (Nat.zero_le j)), ?_⟩
    intro x hsx hxt hxK
    have hx : x ∈ Icc ρ (b j) := ⟨hs.1.trans hsx.le, hxt.le.trans ht.2⟩
    have hleft : u < f j x := by
      rw [← hfs]
      exact h.increasing j hs hx hsx
    have hright : f j x < v := by
      rw [← hft]
      exact h.increasing j hx ht hxt
    exact hgap.avoids hleft hright (h.invariant j hx hxK)
  · have hbound := h.slope j hs ht hst
    rw [hfs, hft] at hbound
    linarith [hgap.nonempty]

/-- Every fixed point lies strictly above the limiting left endpoint. -/
theorem IntervalGapFillingData.limit_lt
    {K : Set ℝ} {ρ : ℝ} {b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IntervalGapFillingData K ρ b f) (j : ℕ) : ρ < b j :=
  (h.decreasing.antitone.le_of_tendsto h.tendsto (j + 1)).trans_lt
    (h.decreasing (Nat.lt_succ_self j))

/-- The preceding interval is nondegenerate; the epsilon here is its actual
length, not an additional numerical or existence assumption. -/
theorem IntervalGapFillingData.exists_pos_interval
    {K : Set ℝ} {ρ : ℝ} {b : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (h : IntervalGapFillingData K ρ b f) :
    ∃ ε : ℝ, 0 < ε ∧ Icc ρ (ρ + ε) ⊆ K := by
  refine ⟨b 0 - ρ, sub_pos.mpr (h.limit_lt 0), ?_⟩
  simpa only [add_sub_cancel] using intervalGapFillingData_interval_subset h

end SingleSpectrum
