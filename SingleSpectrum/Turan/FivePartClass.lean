/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ComponentLagrangian
public import SingleSpectrum.Lagrangian.Substitution

/-!
# The five-part avoidance class

The witnesses are actual legal colorings of finite three-graphs.  For color
`j`, a homomorphism from `F j` whose entire image has color `j` is forbidden.
This is precisely avoidance inside the subgraph induced by that color.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {U : Fin 5 → Type*} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
  (F : ∀ j, RGraph 3 (U j))
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def FivePartColoring (H : RGraph 3 V) (c : V → Fin 5) : Prop :=
  H.LegalColoring c ∧ ∀ j, ¬ ∃ φ : Hom (F j) H, ∀ v, c (φ v) = j

def FivePartAvoiding (H : RGraph 3 V) : Prop := ∃ c, FivePartColoring F H c

omit [∀ j, Fintype (U j)] [Fintype V] [Fintype W] in
theorem FivePartColoring.comp {H : RGraph 3 V} {K : RGraph 3 W}
    {c : W → Fin 5} (hc : FivePartColoring F K c) (g : Hom H K) :
    FivePartColoring F H (fun v => c (g v)) := by
  refine ⟨hc.1.comp g,?_⟩
  intro j h
  obtain ⟨φ,hφ⟩ := h
  exact hc.2 j ⟨g.comp φ,hφ⟩

omit [∀ j, Fintype (U j)] [Fintype V] [Fintype W] in
theorem FivePartAvoiding.inverse_hom {H : RGraph 3 V} {K : RGraph 3 W}
    (hK : FivePartAvoiding F K) (g : Hom H K) : FivePartAvoiding F H := by
  obtain ⟨c,hc⟩ := hK
  exact ⟨fun v => c (g v),hc.comp F g⟩

omit [∀ j, Fintype (U j)] in
theorem FivePartColoring.noHom_restrict {H : RGraph 3 V} {c : V → Fin 5}
    (hc : FivePartColoring F H c) (j : Fin 5) :
    ¬ Nonempty (Hom (F j) (H.restrict (partitionClass c j))) := by
  rintro ⟨φ⟩
  apply hc.2 j
  refine ⟨(H.restrictEmbedding (partitionClass c j)).toHom.comp φ,?_⟩
  intro v
  exact mem_partitionClass.mp (φ v).property

/-- Keeping only induced edges or restricting the vertex type gives the
same polynomial at the naturally restricted vector. -/
theorem polynomial_induce_eq_restrict (H : RGraph 3 V) (s : Finset V) (x : V → ℝ) :
    (H.induce s).polynomial x = (H.restrict s).polynomial (fun v => x v.val) := by
  have hext : extendWeight s (fun v : s => x v.val) = fun v => if v ∈ s then x v else 0 := by
    funext v
    by_cases hv : v ∈ s
    · simpa only [hv,ite_true] using extendWeight_apply_mem s (fun w : s => x w.val) ⟨v,hv⟩
    · simp only [hv,ite_false,extendWeight_apply_not_mem s _ hv]
  rw [polynomial_restrict,hext,polynomial_induce_eq_mask]

omit [∀ j, Fintype (U j)] in
theorem FivePartColoring.internal_polynomial_le {H : RGraph 3 V} {c : V → Fin 5}
    (hc : FivePartColoring F H c) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (j : Fin 5) :
    (H.induce (partitionClass c j)).polynomial x ≤
      (F j).turanDensity * (pushWeight c x j) ^ 3 := by
  have hlag := lagrangian_le_turanDensity_of_noHom (hc.noHom_restrict F j)
  have hpoly := (H.restrict (partitionClass c j)).polynomial_le_mass_pow_lagrangian
    (by decide) (fun v => hx v.val)
  have hmass : (∑ v : partitionClass c j, x v.val) = pushWeight c x j := by
    simpa only [partitionClass,pushWeight] using (Finset.sum_coe_sort (partitionClass c j) x)
  rw [polynomial_induce_eq_restrict]
  rw [hmass] at hpoly
  exact hpoly.trans (by
    rw [mul_comm (F j).turanDensity]
    exact mul_le_mul_of_nonneg_left hlag (pow_nonneg (pushWeight_nonneg c hx j) _))

theorem crossingSubgraph_polynomial_le_complete_five (H : RGraph 3 V)
    (c : V → Fin 5) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    (crossingSubgraph H c).polynomial x ≤ 6 * thirdElementary (pushWeight c x) := by
  have hsub : (crossingSubgraph H c).edges ⊆
      ((complete : RGraph 3 (Fin 5)).samplePullback c).edges := by
    intro e he
    apply mem_samplePullback.mpr
    exact ⟨H.uniform e (mem_crossingSubgraph.mp he).1,mem_complete.mpr (mem_crossingSubgraph.mp he).2⟩
  have h := polynomial_mono hsub hx
  rwa [polynomial_samplePullback,polynomial_complete_five] at h

omit [∀ j, Fintype (U j)] in
theorem FivePartColoring.polynomial_le_fivePart {H : RGraph 3 V} {c : V → Fin 5}
    (hc : FivePartColoring F H c) {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    H.polynomial x ≤ fivePart (fun j => (F j).turanDensity) := by
  calc
    H.polynomial x = (∑ j, (H.induce (partitionClass c j)).polynomial x) +
        (crossingSubgraph H c).polynomial x := polynomial_legal_partition H c hc.1 x
    _ ≤ (∑ j, (F j).turanDensity * (pushWeight c x j) ^ 3) +
        6 * thirdElementary (pushWeight c x) :=
      add_le_add (Finset.sum_le_sum (fun j _ => hc.internal_polynomial_le F hx.1 j))
        (crossingSubgraph_polynomial_le_complete_five H c hx.1)
    _ ≤ fivePart (fun j => (F j).turanDensity) :=
      objective_le_fivePart _ (pushWeight_mem_simplex c hx)

omit [∀ j, Fintype (U j)] in
theorem FivePartAvoiding.lagrangian_le_fivePart {H : RGraph 3 V}
    (hH : FivePartAvoiding F H) : H.lagrangian ≤ fivePart (fun j => (F j).turanDensity) := by
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    exact (F 0).turanDensity_nonneg.trans (le_fivePart (fun j => (F j).turanDensity) 0)
  · obtain ⟨c,hc⟩ := hH
    exact H.lagrangian_le (fun _ hx => hc.polynomial_le_fivePart F hx)

section Substitution

variable {A : Fin 5 → Type*} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem substitution_legal (T : ∀ j, RGraph 3 (A j)) :
    (substitution T).LegalColoring Sigma.fst := by
  intro e he
  rcases mem_substitution.mp he with ⟨j,hj⟩ | hc
  · left
    intro u hu v hv
    exact (internalPart_edge_fst T j hj hu).trans (internalPart_edge_fst T j hj hv).symm
  · right
    apply Finset.card_image_iff.mp
    exact hc.2.trans hc.1.symm

omit [∀ j, Fintype (U j)] in
theorem substitution_fivePartAvoiding [∀ j, Nonempty (A j)]
    (T : ∀ j, RGraph 3 (A j)) (hT : ∀ j, ¬ Nonempty (Hom (F j) (T j))) :
    FivePartAvoiding F (substitution T) := by
  classical
  refine ⟨Sigma.fst,substitution_legal T,?_⟩
  intro j h
  obtain ⟨φ,hφ⟩ := h
  let proj : Sigma A → A j := Function.invFun (Sigma.mk j)
  have hproj (v : A j) : proj ⟨j,v⟩ = v :=
    Function.leftInverse_invFun (Function.Embedding.sigmaMk j).injective v
  apply hT j
  refine ⟨{ toFun := fun v => proj (φ v), map_edge := ?_ }⟩
  intro e he
  have hmap := φ.map_mem he
  rcases mem_substitution.mp hmap with ⟨k,hk⟩ | hc
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(F j).uniform e he]; decide)
    have hkj : k = j := (internalPart_edge_fst T k hk (Finset.mem_image_of_mem φ hv)).symm.trans (hφ v)
    subst k
    obtain ⟨a,ha,heq⟩ := mem_map.mp hk
    change e.image (proj ∘ φ) ∈ (T j).edges
    rw [← Finset.image_image,← heq,Finset.image_image]
    change a.image (fun v => proj ⟨j,v⟩) ∈ (T j).edges
    simpa [hproj] using ha
  · have hsub : (e.image φ).image Sigma.fst ⊆ {j} := by
      intro k hk
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
      simpa using hφ v
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hle
    omega

end Substitution

end SingleSpectrum.RGraph
