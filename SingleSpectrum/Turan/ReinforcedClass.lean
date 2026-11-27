/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.SuspensionClass
public import SingleSpectrum.Lagrangian.LegalColorCount
public import SingleSpectrum.Analysis.UniformityTransfer
public import SingleSpectrum.Hypergraph.Reinforced

/-! # The reinforced legal-coloring class

The first induced color class belongs to the actual suspension-avoidance
class; all other induced color classes have no edges. This is `S_F` in
Section 7.2, with `n+1` colors and uniformity `k+3`.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

variable {W : Type} [DecidableEq W] (F : RGraph 3 W) (k n : ℕ)

def ReinforcedColoring {V : Type} [Fintype V] [DecidableEq V]
    (H : RGraph (k + 3) V) (c : V → Fin (n + 1)) : Prop :=
  H.LegalColoring c ∧
    SuspensionAvoiding F k (H.restrict (partitionClass c 0)) ∧
    ∀ j ≠ 0, (H.restrict (partitionClass c j)).edges = ∅

def ReinforcedAvoiding {V : Type} [Fintype V] [DecidableEq V]
    (H : RGraph (k + 3) V) : Prop := ∃ c, ReinforcedColoring F k n H c

namespace RGraph

def Hom.partitionRestriction {r : ℕ} {V U I : Type*}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype I] [DecidableEq I] {H : RGraph r V} {K : RGraph r U}
    (f : Hom H K) (c : U → I) (j : I) :
    Hom (H.restrict (partitionClass (fun v => c (f v)) j))
      (K.restrict (partitionClass c j)) where
  toFun := fun v => ⟨f v.val, by simpa only [mem_partitionClass] using v.property⟩
  map_edge := by
    intro e he
    apply mem_restrict.mpr
    simpa only [Finset.image_image, Function.comp_def] using
      f.map_mem (mem_restrict.mp he)

theorem polynomial_induce_eq_restrict_uniform {r : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (H : RGraph r V) (s : Finset V) (x : V → ℝ) :
    (H.induce s).polynomial x = (H.restrict s).polynomial (fun v => x v.val) := by
  have hext : extendWeight s (fun v : s => x v.val) = fun v => if v ∈ s then x v else 0 := by
    funext v
    by_cases hv : v ∈ s
    · simpa only [hv, ite_true] using extendWeight_apply_mem s (fun w : s => x w.val) ⟨v, hv⟩
    · simp only [hv, ite_false, extendWeight_apply_not_mem s _ hv]
  rw [polynomial_restrict, hext, polynomial_induce_eq_mask]

end RGraph

theorem ReinforcedColoring.comp {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {H : RGraph (k + 3) V} {K : RGraph (k + 3) U}
    {c : U → Fin (n + 1)} (hc : ReinforcedColoring F k n K c) (f : Hom H K) :
    ReinforcedColoring F k n H (fun v => c (f v)) := by
  refine ⟨hc.1.comp f, hc.2.1.inverse_hom F k (f.partitionRestriction c 0), ?_⟩
  intro j hj
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  have h := (f.partitionRestriction c j).map_mem he
  rw [hc.2.2 j hj] at h
  exact Finset.notMem_empty _ h

theorem ReinforcedAvoiding.inverse_hom {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {H : RGraph (k + 3) V} {K : RGraph (k + 3) U}
    (hK : ReinforcedAvoiding F k n K) (f : Hom H K) : ReinforcedAvoiding F k n H := by
  obtain ⟨c, hc⟩ := hK
  exact ⟨fun v => c (f v), hc.comp F k n f⟩

theorem reinforcedAvoiding_homClosed : HomClosed (ReinforcedAvoiding F k n) := by
  intro V U _ _ _ _ H T f hT
  exact hT.inverse_hom F k n f

theorem ReinforcedColoring.polynomial_le {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} {c : V → Fin (n + 1)}
    (hc : ReinforcedColoring F k n H c) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    H.polynomial x ≤ reinforcedCompleteMaximum (k + 3) n (suspensionFactor k) F.turanDensity := by
  have hsum : (∑ j, (H.induce (partitionClass c j)).polynomial x) =
      (H.induce (partitionClass c 0)).polynomial x := by
    apply Finset.sum_eq_single 0
    · intro j _ hj
      rw [polynomial_induce_eq_restrict_uniform]
      simp only [RGraph.polynomial, hc.2.2 j hj, Finset.sum_empty, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hmass : (∑ v : partitionClass c 0, x v.val) = pushWeight c x 0 := by
    simpa only [partitionClass, pushWeight] using (Finset.sum_coe_sort (partitionClass c 0) x)
  have hinternal := (H.restrict (partitionClass c 0)).polynomial_le_mass_pow_lagrangian
    (by omega : 0 < k + 3) (fun v => hx.1 v.val)
  rw [hmass] at hinternal
  have hD := hc.2.1.lagrangian_le F k
  have hpow : 0 ≤ (pushWeight c x 0) ^ (k + 3) :=
    pow_nonneg (pushWeight_nonneg c hx.1 0) _
  calc
    H.polynomial x = (H.restrict (partitionClass c 0)).polynomial (fun v => x v.val) +
        (rainbowSubgraph H c).polynomial x := by
      rw [polynomial_legal_partition_uniform H c (by omega) hc.1, hsum,
        polynomial_induce_eq_restrict_uniform]
    _ ≤ suspensionFactor k * F.turanDensity * (pushWeight c x 0) ^ (k + 3) +
        (complete : RGraph (k + 3) (Fin (n + 1))).polynomial (pushWeight c x) := by
      apply add_le_add _ (rainbowSubgraph_polynomial_le_complete H c hx.1)
      exact hinternal.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hD hpow)
    _ ≤ _ := objective_le_reinforcedCompleteMaximum _ _ _ _ (pushWeight_mem_simplex c hx)

theorem ReinforcedAvoiding.lagrangian_le {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : ReinforcedAvoiding F k n H) :
    H.lagrangian ≤ reinforcedCompleteMaximum (k + 3) n (suspensionFactor k) F.turanDensity := by
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    obtain ⟨x, hx, hmax⟩ := reinforcedCompleteMaximum_exists (k + 3) n
      (suspensionFactor k) F.turanDensity
    rw [← hmax]
    unfold reinforcedCompleteObjective
    exact add_nonneg (mul_nonneg (mul_nonneg (suspensionFactor_pos k).le F.turanDensity_nonneg)
      (pow_nonneg (hx.1 0) _)) (polynomial_nonneg _ hx.1)
  · obtain ⟨c, hc⟩ := hH
    exact H.lagrangian_le (fun _ hx => hc.polynomial_le F k n hx)

theorem reinforced_mem_reinforcedAvoiding {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : SuspensionAvoiding F k H) :
    ReinforcedAvoiding F k n (reinforced H n) := by
  refine ⟨reinforcedColor, reinforced_legal H,
    hH.inverse_hom F k (reinforcedBaseHom H (by omega)), ?_⟩
  intro j hj
  exact reinforced_otherClass_edgeless H (by omega) hj

end SingleSpectrum
