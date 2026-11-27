/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.TemplateSubstitution
public import SingleSpectrum.Lagrangian.Restriction
public import SingleSpectrum.Turan.LagrangianLowerBound
public import SingleSpectrum.Hypergraph.CycleComponents
public import SingleSpectrum.Combinatorics.MultiProductColoring
public import Mathlib.Data.Fintype.Quotient

/-!
# Cycle components of an optimal support

Lemma 5.3 requires an optimal weighting which is strictly positive on every
vertex.  Two-coverage alone is not enough.  We state that assumption explicitly
and then apply the result to the positive support of a minimal optimal vector.

Instead of concentrating class masses at representatives, a partition
substitution on `V(H) × V(T)` realizes the same key inequality directly.
The exact ordinary Turán density is used; the passage to the supremum of
homomorphism-free Lagrangians follows from two-coverage of the tight cycle.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
  [DecidableEq V] [DecidableEq W] [DecidableEq I]

theorem crossing_add_classMass_cubes_mul_lagrangian_le_turan
    [Nonempty W] {H : RGraph 3 V} {c : V → I}
    (hcopies : CycleCopiesMonochromatic H c) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {T : RGraph 3 W}
    (hT : ¬ Nonempty (Hom tightFiveCycle T)) :
    (crossingSubgraph H c).polynomial x +
      (∑ i, (pushWeight c x i) ^ 3) * T.lagrangian ≤ tightFiveCycle.turanDensity := by
  obtain ⟨y,hy,hopt⟩ := T.exists_optimal
  have hbound := polynomial_le_turanDensity_of_noHom
    (no_cycle_hom_partitionSubstitution hcopies hT) (tensorWeight_mem_simplex hx hy)
  rwa [polynomial_partitionSubstitution_tensor H c T x hy.2,hopt] at hbound

/-- Taking the supremum over all cycle-free internal graphs gives the second
inequality in Lemma 5.3.  Empty target types are handled separately. -/
theorem crossing_add_classMass_cubes_mul_turan_le_turan
    {H : RGraph 3 V} {c : V → I}
    (hcopies : CycleCopiesMonochromatic H c) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    (crossingSubgraph H c).polynomial x +
      (∑ i, (pushWeight c x i) ^ 3) * tightFiveCycle.turanDensity ≤
        tightFiveCycle.turanDensity := by
  let p := (crossingSubgraph H c).polynomial x
  let S := ∑ i, (pushWeight c x i) ^ 3
  change p + S * tightFiveCycle.turanDensity ≤ tightFiveCycle.turanDensity
  have hp : p ≤ tightFiveCycle.turanDensity :=
    polynomial_le_turanDensity_of_noHom (no_cycle_hom_crossingSubgraph hcopies) hx
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => pow_nonneg (pushWeight_nonneg c hx.1 i) _)
  rcases hS.eq_or_lt with hzero | hpos
  · simp only [← hzero,zero_mul,add_zero]
    exact hp
  have hC : tightFiveCycle.edges.Nonempty := ⟨{0,1,2},by decide⟩
  have hsup : homAvoidingLagrangianSup tightFiveCycle ≤
      (tightFiveCycle.turanDensity - p) / S := by
    apply csSup_le (homAvoidingLagrangianValues_nonempty hC)
    rintro a ⟨n,T,hT,rfl⟩
    cases isEmpty_or_nonempty (Fin n)
    · rw [lagrangian_of_isEmpty]
      exact div_nonneg (sub_nonneg.mpr hp) hpos.le
    · have h := crossing_add_classMass_cubes_mul_lagrangian_le_turan hcopies hx hT
      apply (le_div_iff₀ hpos).mpr
      change p + S * T.lagrangian ≤ tightFiveCycle.turanDensity at h
      nlinarith
  have hpi : tightFiveCycle.turanDensity ≤ (tightFiveCycle.turanDensity - p) / S :=
    (turanDensity_eq_homAvoidingLagrangianSup_of_twoCovered hC
      tightFiveCycle_twoCovered).le.trans hsup
  have h := (le_div_iff₀ hpos).mp hpi
  nlinarith

omit [DecidableEq V] in
/-- A full-support probability vector gives total cubed class mass below one
whenever two vertices have different class labels. -/
theorem classMass_sum_cube_lt_one {c : V → I} {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) (hpos : ∀ v, 0 < x v)
    {u v : V} (huv : c u ≠ c v) : ∑ i, (pushWeight c x i) ^ 3 < 1 := by
  let s := pushWeight c x
  have hs : s ∈ probabilitySimplex I := pushWeight_mem_simplex c hx
  have hmass (w : V) : 0 < s (c w) := by
    apply (hpos w).trans_le
    exact Finset.single_le_sum (fun z _ => hx.1 z)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w,rfl⟩)
  have hpair : s (c u) + s (c v) ≤ 1 := by
    calc
      s (c u) + s (c v) = ∑ i ∈ ({c u,c v} : Finset I), s i := by simp [huv]
      _ ≤ ∑ i, s i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => hs.1 i)
      _ = 1 := hs.2
  have hu : s (c u) < 1 := by have hv := hmass v; linarith
  calc
    (∑ i, (pushWeight c x i) ^ 3) < ∑ i, s i := by
      apply Finset.sum_lt_sum
      · intro i _
        have h0 := hs.1 i
        have h1 := simplex_le_one hs i
        have hsq : s i ^ 2 ≤ s i := by nlinarith
        change s i ^ 3 ≤ s i
        nlinarith [mul_nonneg h0 (sub_nonneg.mpr hsq)]
      · exact ⟨c u,Finset.mem_univ _,pow_lt_self_of_lt_one₀ (hmass u) hu (by decide)⟩
    _ = 1 := hs.2

/-- Any legal class map making every cycle copy monochromatic is constant on
a full-support optimum above the cycle Turán density. -/
theorem legal_partition_constant_of_full_support_optimal
    {H : RGraph 3 V} {c : V → I} {x : V → ℝ}
    (hc : H.LegalColoring c) (hcopies : CycleCopiesMonochromatic H c)
    (hx : H.IsOptimal x) (hpos : ∀ v, 0 < x v)
    (hlarge : tightFiveCycle.turanDensity < H.lagrangian) :
    ∀ u v, c u = c v := by
  intro u v
  by_contra huv
  have hS := classMass_sum_cube_lt_one hx.1 hpos huv
  have hfirst := polynomial_le_crossing_add_classMass_cubes H c hc hx.1.1
  rw [hx.2] at hfirst
  have hsecond := crossing_add_classMass_cubes_mul_turan_le_turan hcopies hx.1
  have hstrict := mul_pos (sub_pos.mpr hS) (sub_pos.mpr hlarge)
  nlinarith

/-- Lemma 5.3 in a form slightly stronger than minimality: an optimal vector
which is positive on all vertices is enough. -/
theorem cycleComponentsUniversal_of_full_support_optimal
    {H : RGraph 3 V} {x : V → ℝ} (hx : H.IsOptimal x)
    (hpos : ∀ v, 0 < x v) (hlarge : tightFiveCycle.turanDensity < H.lagrangian) :
    H.CycleComponentsUniversal := by
  classical
  let c := Quotient.mk (cycleComponentSetoid H)
  have hcopies : CycleCopiesMonochromatic H c := by
    intro copy a b
    exact Quotient.sound (CycleComponentRel.cycle copy a b)
  have hc := legal_partition_constant_of_full_support_optimal
    (cycleComponent_quotient_legal H) hcopies hx hpos hlarge
  intro u v
  exact Quotient.exact (hc u v)

/-- Lemma 5.3 for the actual graph on the positive support of an optimum. -/
theorem IsOptimal.restrict_cycleComponentsUniversal {H : RGraph 3 V} {x : V → ℝ}
    (hx : H.IsOptimal x) (hlarge : tightFiveCycle.turanDensity < H.lagrangian) :
    (H.restrict (weightSupport x)).CycleComponentsUniversal := by
  have hlag : (H.restrict (weightSupport x)).lagrangian = H.lagrangian := by
    rw [lagrangian_restrict_eq_induce H _ (weightSupport_nonempty hx.1)]
    exact hx.lagrangian_induce_weightSupport
  have hopt : (H.restrict (weightSupport x)).IsOptimal (restrictProbability x) := by
    refine ⟨restrictProbability_mem_simplex hx.1,?_⟩
    rw [polynomial_restrictProbability H hx.1,hlag,hx.2]
  apply cycleComponentsUniversal_of_full_support_optimal hopt (restrictProbability_pos x)
  rwa [hlag]

theorem IsMinimalOptimal.restrict_cycleComponentsUniversal {H : RGraph 3 V} {x : V → ℝ}
    (hx : H.IsMinimalOptimal x) (hlarge : tightFiveCycle.turanDensity < H.lagrangian) :
    (H.restrict (weightSupport x)).CycleComponentsUniversal :=
  hx.1.restrict_cycleComponentsUniversal hlarge

end SingleSpectrum.RGraph

namespace SingleSpectrum

open RGraph

/-- Proposition 5.4 on the actual positive supports of minimal optimal
vectors.  The component conclusion is now proved from the Lagrangian
threshold, rather than included among the hypotheses. -/
theorem legal_pi_minimal_support_product_depends_on_one_coordinate
    {m : ℕ} (hm : 1 ≤ m) {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph 3 (V i)) (x : ∀ i, V i → ℝ)
    (hx : ∀ i, (H i).IsMinimalOptimal (x i))
    (hlarge : ∀ i, tightFiveCycle.turanDensity < (H i).lagrangian)
    {f : (∀ i, weightSupport (x i)) → Fin 5}
    (hf : (pi (fun i => (H i).restrict (weightSupport (x i)))).LegalColoring f) :
    ∃ i : Fin m, ∃ g : weightSupport (x i) → Fin 5, ∀ v, f v = g (v i) := by
  classical
  have hnontrivial (i : Fin m) : Nontrivial (weightSupport (x i)) := by
    have hpos : 0 < ((H i).restrict (weightSupport (x i))).lagrangian := by
      rw [(hx i).restrict_lagrangian]
      exact tightFiveCycle.turanDensity_nonneg.trans_lt (hlarge i)
    have hcard := card_le_of_edge (edges_nonempty_of_lagrangian_pos _ hpos)
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [Fintype.card_coe]
    omega
  let : ∀ i, Nontrivial (weightSupport (x i)) := hnontrivial
  exact legal_pi_product_depends_on_one_coordinate hm
    (fun i => (H i).restrict (weightSupport (x i)))
    (fun i => (hx i).restrict_twoCovered)
    (fun i => (hx i).restrict_cycleComponentsUniversal (hlarge i)) hf

end SingleSpectrum

namespace SingleSpectrum

open RGraph

/-- Proposition 5.4 for arbitrary nonempty finite index types, on the actual
positive supports of the given minimal optimal vectors. -/
theorem legal_finite_minimal_support_product_depends_on_one_coordinate
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph 3 (V i)) (x : ∀ i, V i → ℝ)
    (hx : ∀ i, (H i).IsMinimalOptimal (x i))
    (hlarge : ∀ i, tightFiveCycle.turanDensity < (H i).lagrangian)
    {f : (∀ i, weightSupport (x i)) → Fin 5}
    (hf : (pi (fun i => (H i).restrict (weightSupport (x i)))).LegalColoring f) :
    ∃ i, ∃ g : weightSupport (x i) → Fin 5, ∀ v, f v = g (v i) := by
  classical
  have hnontrivial (i : ι) : Nontrivial (weightSupport (x i)) := by
    have hpos : 0 < ((H i).restrict (weightSupport (x i))).lagrangian := by
      rw [(hx i).restrict_lagrangian]
      exact tightFiveCycle.turanDensity_nonneg.trans_lt (hlarge i)
    have hcard := card_le_of_edge (edges_nonempty_of_lagrangian_pos _ hpos)
    apply Fintype.one_lt_card_iff_nontrivial.mp
    rw [Fintype.card_coe]
    omega
  let : ∀ i, Nontrivial (weightSupport (x i)) := hnontrivial
  exact legal_finite_product_depends_on_one_coordinate
    (fun i => (H i).restrict (weightSupport (x i)))
    (fun i => (hx i).restrict_twoCovered)
    (fun i => (hx i).restrict_cycleComponentsUniversal (hlarge i)) hf

end SingleSpectrum
