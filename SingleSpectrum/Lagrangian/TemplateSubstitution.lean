/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.TemplateSubstitution
public import SingleSpectrum.Lagrangian.Sampling

/-! # Exact polynomial identities for partition substitution -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V W I : Type*} [Fintype V] [Fintype W] [Fintype I]
  [DecidableEq V] [DecidableEq W] [DecidableEq I]

omit [Fintype V] in
theorem polynomial_induce_eq_mask {r : ℕ} (H : RGraph r V)
    (s : Finset V) (x : V → ℝ) :
    (H.induce s).polynomial x = H.polynomial (fun v => if v ∈ s then x v else 0) := by
  unfold polynomial induce
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  by_cases hsub : e ⊆ s
  · simp only [hsub,ite_true]
    apply Finset.prod_congr rfl
    intro v hv
    simp [hsub hv]
  · obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp hsub
    simp only [hsub,ite_false]
    exact (Finset.prod_eq_zero hv (by simp [hvs])).symm

omit [Fintype I] in
theorem polynomial_partitionClass (H : RGraph 3 V) (c : V → I)
    (i : I) (x : V → ℝ) :
    (H.induce (partitionClass c i)).polynomial x =
      H.polynomial (fun v => if c v = i then x v else 0) := by
  simp only [polynomial_induce_eq_mask,mem_partitionClass]

/-- Exact separation of the internal and crossing contributions of a legal
class map. -/
theorem polynomial_legal_partition (H : RGraph 3 V) (c : V → I)
    (hc : H.LegalColoring c) (x : V → ℝ) :
    H.polynomial x = (∑ i, (H.induce (partitionClass c i)).polynomial x) +
      (crossingSubgraph H c).polynomial x := by
  have hpairwise : ∀ i j : I, i ≠ j →
      Disjoint (H.induce (partitionClass c i)).edges (H.induce (partitionClass c j)).edges := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by
      rw [H.uniform e (mem_induce.mp hi).1]; decide)
    exact hij ((mem_partitionClass.mp ((mem_induce.mp hi).2 hv)).symm.trans
      (mem_partitionClass.mp ((mem_induce.mp hj).2 hv)))
  have hdisjoint : Disjoint
      (Finset.univ.biUnion (fun i => (H.induce (partitionClass c i)).edges))
      (crossingSubgraph H c).edges := by
    apply Finset.disjoint_left.mpr
    intro e he hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    have hsub : e.image c ⊆ {i} := by
      intro j hj
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
      simpa using (mem_partitionClass.mp ((mem_induce.mp hi).2 hv))
    have hle := Finset.card_le_card hsub
    have hcard := (mem_crossingSubgraph.mp hx).2
    simp only [Finset.card_singleton] at hle
    omega
  have hedges : H.edges =
      (Finset.univ.biUnion (fun i => (H.induce (partitionClass c i)).edges)) ∪
        (crossingSubgraph H c).edges := by
    ext e
    constructor
    · intro he
      rcases hc e he with hm | hr
      · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [H.uniform e he]; decide)
        apply Finset.mem_union_left
        apply Finset.mem_biUnion.mpr
        refine ⟨c v,Finset.mem_univ _,mem_induce.mpr ⟨he,?_⟩⟩
        intro u hu
        exact mem_partitionClass.mpr (hm u hu v hv)
      · apply Finset.mem_union_right
        exact mem_crossingSubgraph.mpr ⟨he,(Finset.card_image_iff.mpr hr).trans (H.uniform e he)⟩
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
        exact (mem_induce.mp hi).1
      · exact (mem_crossingSubgraph.mp he).1
  have hsum : (∑ e ∈ Finset.univ.biUnion
      (fun i => (H.induce (partitionClass c i)).edges), ∏ v ∈ e, x v) =
      ∑ i, ∑ e ∈ (H.induce (partitionClass c i)).edges, ∏ v ∈ e, x v := by
    apply Finset.sum_biUnion
    intro i _ j _ hij
    exact hpairwise i j hij
  conv_lhs => unfold polynomial; rw [hedges,Finset.sum_union hdisjoint,hsum,mul_add,Finset.mul_sum]
  rfl

/-- The contribution inside each class is bounded by the cube of its mass
times the original graph's Lagrangian. -/
theorem polynomial_le_crossing_add_classMass_cubes (H : RGraph 3 V) (c : V → I)
    (hc : H.LegalColoring c) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (crossingSubgraph H c).polynomial x +
      (∑ i, (pushWeight c x i) ^ 3) * H.lagrangian := by
  rw [polynomial_legal_partition H c hc]
  have hbound (i : I) : (H.induce (partitionClass c i)).polynomial x ≤
      (pushWeight c x i) ^ 3 * H.lagrangian := by
    rw [polynomial_partitionClass]
    have hmask : ∀ v, 0 ≤ (if c v = i then x v else 0) := by
      intro v
      split_ifs
      · exact hx v
      · exact le_rfl
    have h := H.polynomial_le_mass_pow_lagrangian (by decide) hmask
    simpa only [pushWeight,Finset.sum_filter] using h
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hbound i)
  rw [← Finset.sum_mul] at hsum
  linarith

def tensorWeight (x : V → ℝ) (y : W → ℝ) : V × W → ℝ := fun p => x p.1 * y p.2

omit [DecidableEq V] [DecidableEq W] in
theorem tensorWeight_mem_simplex {x : V → ℝ} {y : W → ℝ}
    (hx : x ∈ probabilitySimplex V) (hy : y ∈ probabilitySimplex W) :
    tensorWeight x y ∈ probabilitySimplex (V × W) := by
  refine ⟨fun p => mul_nonneg (hx.1 p.1) (hy.1 p.2),?_⟩
  simp only [tensorWeight,Fintype.sum_prod_type,← Finset.mul_sum,hy.2,mul_one,hx.2]

omit [DecidableEq W] in
theorem pushWeight_tensor_fst (x : V → ℝ) {y : W → ℝ}
    (hy : ∑ w, y w = 1) : pushWeight Prod.fst (tensorWeight x y) = x := by
  funext v
  unfold pushWeight tensorWeight
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only
  calc
    (∑ a : V, ∑ b : W, if a = v then x a * y b else 0) =
        ∑ b : W, if v = v then x v * y b else 0 := by
      apply Finset.sum_eq_single v
      · intro a _ hav
        simp [hav]
      · intro hv
        exact (hv (Finset.mem_univ v)).elim
    _ = x v := by simp only [ite_true,← Finset.mul_sum,hy,mul_one]

omit [Fintype I] [DecidableEq V] in
theorem pushWeight_tensor_snd_mask (c : V → I) (i : I) (x : V → ℝ) (y : W → ℝ) :
    pushWeight Prod.snd (fun p : V × W => if c p.1 = i then tensorWeight x y p else 0) =
      fun w => pushWeight c x i * y w := by
  funext w
  unfold pushWeight tensorWeight
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only
  simp only [Finset.sum_ite_eq',ite_mul,zero_mul,Finset.sum_filter,Finset.sum_mul,
    Finset.mem_univ,ite_true]

omit [Fintype I] in
theorem polynomial_partitionInternal_tensor (c : V → I) (T : RGraph 3 W)
    (i : I) (x : V → ℝ) (y : W → ℝ) :
    (partitionInternal c T i).polynomial (tensorWeight x y) =
      (pushWeight c x i) ^ 3 * T.polynomial y := by
  rw [partitionInternal,polynomial_partitionClass,polynomial_samplePullback,
    pushWeight_tensor_snd_mask,T.polynomial_mul]

omit [Fintype I] in
theorem polynomial_partitionCrossing_tensor (H : RGraph 3 V) (c : V → I)
    (x : V → ℝ) {y : W → ℝ} (hy : ∑ w, y w = 1) :
    (partitionCrossing (W := W) H c).polynomial (tensorWeight x y) =
      (crossingSubgraph H c).polynomial x := by
  rw [partitionCrossing,polynomial_samplePullback,pushWeight_tensor_fst x hy]

theorem polynomial_partitionSubstitution (H : RGraph 3 V) (c : V → I)
    (T : RGraph 3 W) (z : V × W → ℝ) :
    (partitionSubstitution H c T).polynomial z =
      (∑ i, (partitionInternal c T i).polynomial z) +
        (partitionCrossing H c).polynomial z := by
  have hsum : (∑ e ∈ Finset.univ.biUnion (fun i => (partitionInternal c T i).edges),
      ∏ v ∈ e, z v) = ∑ i, ∑ e ∈ (partitionInternal c T i).edges, ∏ v ∈ e, z v := by
    apply Finset.sum_biUnion
    intro i _ j _ hij
    exact partitionInternal_pairwise_disjoint c T hij
  unfold polynomial partitionSubstitution
  dsimp only
  rw [Finset.sum_union (partitionInternal_union_crossing_disjoint H c T),hsum,mul_add,
    Finset.mul_sum]

/-- The key identity in Lemma 5.3.  It realizes the crossing contribution
without the intermediate selection of one representative per class. -/
theorem polynomial_partitionSubstitution_tensor (H : RGraph 3 V) (c : V → I)
    (T : RGraph 3 W) (x : V → ℝ) {y : W → ℝ} (hy : ∑ w, y w = 1) :
    (partitionSubstitution H c T).polynomial (tensorWeight x y) =
      (crossingSubgraph H c).polynomial x +
        (∑ i, (pushWeight c x i) ^ 3) * T.polynomial y := by
  rw [polynomial_partitionSubstitution,polynomial_partitionCrossing_tensor H c x hy]
  simp_rw [polynomial_partitionInternal_tensor]
  rw [← Finset.sum_mul,add_comm]

end SingleSpectrum.RGraph
