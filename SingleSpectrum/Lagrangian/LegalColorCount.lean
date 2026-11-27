/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.SymmetricTupleWeights
public import SingleSpectrum.Lagrangian.TemplateSubstitution
public import SingleSpectrum.Lagrangian.Restriction
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Legal color counts on a full-support optimum

Lemma 7.3 holds for any optimal probability vector positive on every vertex.
Minimality of its support is not needed: the total `r`th power of the class
masses is strictly below one for a nonconstant coloring, which already gives
the required strict inequality. The final corollary applies this strengthened
statement to the actual positive support of a minimal optimum.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

/-- The subgraph of edges whose colors are all distinct, for arbitrary
uniformity. -/
def rainbowSubgraph (H : RGraph r V) (c : V → I) : RGraph r V where
  edges := H.edges.filter (fun e => (e.image c).card = r)
  uniform := by intro e he; exact H.uniform e (Finset.mem_filter.mp he).1

omit [Fintype V] [Fintype I] in
@[simp] theorem mem_rainbowSubgraph {H : RGraph r V} {c : V → I} {e : Finset V} :
    e ∈ (rainbowSubgraph H c).edges ↔ e ∈ H.edges ∧ (e.image c).card = r := by
  simp [rainbowSubgraph]

/-- Exact monochromatic/rainbow decomposition, valid for `r ≥ 2`. -/
theorem polynomial_legal_partition_uniform (H : RGraph r V) (c : V → I)
    (hr : 2 ≤ r) (hc : H.LegalColoring c) (x : V → ℝ) :
    H.polynomial x = (∑ i, (H.induce (partitionClass c i)).polynomial x) +
      (rainbowSubgraph H c).polynomial x := by
  have hpairwise : ∀ i j : I, i ≠ j →
      Disjoint (H.induce (partitionClass c i)).edges (H.induce (partitionClass c j)).edges := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by
      rw [H.uniform e (mem_induce.mp hi).1]; omega)
    exact hij ((mem_partitionClass.mp ((mem_induce.mp hi).2 hv)).symm.trans
      (mem_partitionClass.mp ((mem_induce.mp hj).2 hv)))
  have hdisjoint : Disjoint
      (Finset.univ.biUnion (fun i => (H.induce (partitionClass c i)).edges))
      (rainbowSubgraph H c).edges := by
    apply Finset.disjoint_left.mpr
    intro e he hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    have hsub : e.image c ⊆ {i} := by
      intro j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
      simpa using (mem_partitionClass.mp ((mem_induce.mp hi).2 hv))
    have hle := Finset.card_le_card hsub
    have hcard := (mem_rainbowSubgraph.mp hx).2
    simp only [Finset.card_singleton] at hle
    omega
  have hedges : H.edges =
      (Finset.univ.biUnion (fun i => (H.induce (partitionClass c i)).edges)) ∪
        (rainbowSubgraph H c).edges := by
    ext e
    constructor
    · intro he
      rcases hc e he with hm | hinj
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [H.uniform e he]; omega)
        apply Finset.mem_union_left
        apply Finset.mem_biUnion.mpr
        refine ⟨c v, Finset.mem_univ _, mem_induce.mpr ⟨he, ?_⟩⟩
        intro u hu
        exact mem_partitionClass.mpr (hm u hu v hv)
      · apply Finset.mem_union_right
        exact mem_rainbowSubgraph.mpr
          ⟨he, (Finset.card_image_iff.mpr hinj).trans (H.uniform e he)⟩
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
        exact (mem_induce.mp hi).1
      · exact (mem_rainbowSubgraph.mp he).1
  have hsum : (∑ e ∈ Finset.univ.biUnion
      (fun i => (H.induce (partitionClass c i)).edges), ∏ v ∈ e, x v) =
      ∑ i, ∑ e ∈ (H.induce (partitionClass c i)).edges, ∏ v ∈ e, x v := by
    apply Finset.sum_biUnion
    intro i _ j _ hij
    exact hpairwise i j hij
  conv_lhs => unfold polynomial; rw [hedges, Finset.sum_union hdisjoint, hsum, mul_add, Finset.mul_sum]
  rfl

theorem polynomial_le_rainbow_add_classMass_powers (H : RGraph r V) (c : V → I)
    (hr : 2 ≤ r) (hc : H.LegalColoring c) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (rainbowSubgraph H c).polynomial x +
      (∑ i, (pushWeight c x i) ^ r) * H.lagrangian := by
  rw [polynomial_legal_partition_uniform H c hr hc]
  have hbound (i : I) : (H.induce (partitionClass c i)).polynomial x ≤
      (pushWeight c x i) ^ r * H.lagrangian := by
    rw [polynomial_induce_eq_mask]
    simp only [mem_partitionClass]
    have hmask : ∀ v, 0 ≤ (if c v = i then x v else 0) := by
      intro v
      split_ifs
      · exact hx v
      · exact le_rfl
    have h := H.polynomial_le_mass_pow_lagrangian (by omega) hmask
    simpa only [pushWeight, Finset.sum_filter] using h
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hbound i)
  rw [← Finset.sum_mul] at hsum
  linarith

theorem rainbowSubgraph_polynomial_le_complete (H : RGraph r V)
    (c : V → I) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (rainbowSubgraph H c).polynomial x ≤
      (complete : RGraph r I).polynomial (pushWeight c x) := by
  have hsub : (rainbowSubgraph H c).edges ⊆
      ((complete : RGraph r I).samplePullback c).edges := by
    intro e he
    apply mem_samplePullback.mpr
    exact ⟨H.uniform e (mem_rainbowSubgraph.mp he).1,
      mem_complete.mpr (mem_rainbowSubgraph.mp he).2⟩
  have h := polynomial_mono hsub hx
  rwa [polynomial_samplePullback] at h

omit [DecidableEq V] in
theorem classMass_sum_pow_lt_one (hr : 2 ≤ r) {c : V → I} {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) (hpos : ∀ v, 0 < x v)
    {u v : V} (huv : c u ≠ c v) : ∑ i, (pushWeight c x i) ^ r < 1 := by
  let s := pushWeight c x
  have hs : s ∈ probabilitySimplex I := pushWeight_mem_simplex c hx
  have hmass (w : V) : 0 < s (c w) := by
    apply (hpos w).trans_le
    exact Finset.single_le_sum (fun z _ => hx.1 z)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩)
  have hpair : s (c u) + s (c v) ≤ 1 := by
    calc
      s (c u) + s (c v) = ∑ i ∈ ({c u, c v} : Finset I), s i := by simp [huv]
      _ ≤ ∑ i, s i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hs.1 i)
      _ = 1 := hs.2
  have hu : s (c u) < 1 := by have hv := hmass v; linarith
  calc
    (∑ i, (pushWeight c x i) ^ r) < ∑ i, s i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact pow_le_of_le_one (hs.1 i) (simplex_le_one hs i) (by omega)
      · exact ⟨c u, Finset.mem_univ _,
          pow_lt_self_of_lt_one₀ (hmass u) hu (by omega)⟩
    _ = 1 := hs.2

theorem legalColoring_constant_of_full_support_above_threshold
    {n : ℕ} {H : RGraph r V} {c : V → Fin n} {x : V → ℝ}
    (hr : 2 ≤ r) (hrn : r ≤ n) (hn : 1 < n)
    (hc : H.LegalColoring c) (hx : H.IsOptimal x) (hpos : ∀ v, 0 < x v)
    (hlarge : nonconstantTupleThreshold r n < H.lagrangian) :
    ∀ u v, c u = c v := by
  intro u v
  by_contra huv
  have hS := classMass_sum_pow_lt_one hr hx.1 hpos huv
  have hfirst := polynomial_le_rainbow_add_classMass_powers H c hr hc hx.1.1
  rw [hx.2] at hfirst
  have hsecond := (rainbowSubgraph_polynomial_le_complete H c hx.1.1).trans
    (rainbow_polynomial_le_nonconstantTupleThreshold hr hrn hn (pushWeight_mem_simplex c hx.1))
  have hstrict := mul_pos (sub_pos.mpr hS) (sub_pos.mpr hlarge)
  nlinarith

/-- Lemma 7.3, strengthened to any full-support optimum. A missing color is
removed by an explicit equivalence with `Fin (q-1)`. -/
theorem legalColoring_constant_or_surjective_of_full_support_optimal
    {H : RGraph r V} {c : V → Fin (r * (r - 1) + 1)} {x : V → ℝ}
    (hr : 4 ≤ r) (hc : H.LegalColoring c)
    (hx : H.IsOptimal x) (hpos : ∀ v, 0 < x v)
    (hlarge : crossingDensity r < H.lagrangian) :
    (∀ u v, c u = c v) ∨ Function.Surjective c := by
  classical
  by_cases hconstant : ∀ u v, c u = c v
  · exact Or.inl hconstant
  right
  by_contra hsurj
  obtain ⟨j, hj⟩ : ∃ j, ∀ v, c v ≠ j := by
    simpa only [Function.Surjective, not_forall, not_exists] using hsurj
  let e := finSuccAboveEquiv j
  let d : V → Fin (r * (r - 1)) := fun v => e.symm ⟨c v, hj v⟩
  have hdrecover (v : V) : (e (d v)).val = c v := by simp [d]
  have hd : H.LegalColoring d := by
    intro a ha
    rcases hc a ha with hm | hinj
    · left
      intro u hu v hv
      exact congrArg e.symm (Subtype.ext (hm u hu v hv))
    · right
      intro u hu v hv huv
      apply hinj hu hv
      simpa only [hdrecover] using congrArg (fun k => (e k).val) huv
  have hrl : r ≤ r * (r - 1) := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ r - 1 by omega)
  have hdconstant := legalColoring_constant_of_full_support_above_threshold
    (by omega) hrl (by omega) hd hx hpos
    ((nonconstantTupleThreshold_lt_crossingDensity hr).trans hlarge)
  apply hconstant
  intro u v
  simpa only [hdrecover] using congrArg (fun k => (e k).val) (hdconstant u v)

theorem IsOptimal.restrict_legalColoring_constant_or_surjective
    {H : RGraph r V} {x : V → ℝ} (hx : H.IsOptimal x)
    (hr : 4 ≤ r) (hlarge : crossingDensity r < H.lagrangian)
    {c : weightSupport x → Fin (r * (r - 1) + 1)}
    (hc : (H.restrict (weightSupport x)).LegalColoring c) :
    (∀ u v, c u = c v) ∨ Function.Surjective c := by
  have hlag : (H.restrict (weightSupport x)).lagrangian = H.lagrangian := by
    rw [lagrangian_restrict_eq_induce H _ (weightSupport_nonempty hx.1)]
    exact hx.lagrangian_induce_weightSupport
  have hopt : (H.restrict (weightSupport x)).IsOptimal (restrictProbability x) := by
    refine ⟨restrictProbability_mem_simplex hx.1, ?_⟩
    rw [polynomial_restrictProbability H hx.1, hlag, hx.2]
  apply legalColoring_constant_or_surjective_of_full_support_optimal hr hc hopt
    (restrictProbability_pos x)
  rwa [hlag]

/-- The paper's minimal-optimal-support formulation of Lemma 7.3. -/
theorem IsMinimalOptimal.restrict_legalColoring_constant_or_surjective
    {H : RGraph r V} {x : V → ℝ} (hx : H.IsMinimalOptimal x)
    (hr : 4 ≤ r) (hlarge : crossingDensity r < H.lagrangian)
    {c : weightSupport x → Fin (r * (r - 1) + 1)}
    (hc : (H.restrict (weightSupport x)).LegalColoring c) :
    (∀ u v, c u = c v) ∨ Function.Surjective c :=
  hx.1.restrict_legalColoring_constant_or_surjective hr hlarge hc

end SingleSpectrum.RGraph
