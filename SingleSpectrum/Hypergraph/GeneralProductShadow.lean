/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.GeneralColoringExtension

/-! # Shadow diameter of products in arbitrary uniformity

For `r ≥ 3`, a nonempty product of two-covered factors with edges has shadow
diameter at most two. Edges are matched by bijections fixing two specified
vertices, so the conclusion concerns the actual categorical product.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V : Type*} [DecidableEq V]

theorem exists_vertex_ne_pair_of_edge_uniform {H : RGraph r V}
    (hr : 3 ≤ r) (hH : H.edges.Nonempty) (u v : V) :
    ∃ w, w ≠ u ∧ w ≠ v := by
  obtain ⟨e, he⟩ := hH
  by_contra h
  push Not at h
  have hsub : e ⊆ {u, v} := by
    intro w _
    by_cases hwu : w = u
    · simp [hwu]
    · simp [h w hwu]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := u) (b := v))
  rw [H.uniform e he] at hcard
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {W : ι → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Vertices differing in every coordinate lie together in a product edge. -/
theorem pi_shadowAdj_of_coordinatewise (hr : 2 ≤ r)
    (H : ∀ i, RGraph r (W i)) (hcover : ∀ i, (H i).TwoCovered)
    {x y : ∀ i, W i} (hxy : ∀ i, x i ≠ y i) : (pi H).ShadowAdj x y := by
  classical
  choose e he hx hy using fun i => hcover i (hxy i)
  let p : Fin r := ⟨0, by omega⟩
  let q : Fin r := ⟨1, by omega⟩
  have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
  have hex (i : ι) : ∃ σ : Fin r ≃ e i,
      σ p = ⟨x i, hx i⟩ ∧ σ q = ⟨y i, hy i⟩ := by
    apply grid_exists_equiv_two_points
    · rw [Fintype.card_fin, Fintype.card_coe, (H i).uniform (e i) (he i)]
    · exact hpq
    · intro h
      exact hxy i (congrArg Subtype.val h)
  choose σ hσp hσq using hex
  let a : Fin r → ∀ i, W i := fun k i => (σ i k).val
  let E : Finset (∀ i, W i) := Finset.univ.image a
  have ha : Function.Injective a := by
    intro k l hkl
    let i := Classical.choice (inferInstance : Nonempty ι)
    apply (σ i).injective
    exact Subtype.ext (congrFun hkl i)
  have hE : E ∈ (pi H).edges := by
    apply mem_pi.mpr
    constructor
    · simp only [E, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
    · intro i
      have himage : E.image (fun z => z i) = e i := by
        ext v
        simp only [E, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
          exact (σ i k).property
        · intro hv
          obtain ⟨k, hk⟩ := (σ i).surjective ⟨v, hv⟩
          exact ⟨a k, ⟨k, rfl⟩, congrArg Subtype.val hk⟩
      rw [himage]
      exact he i
  have hap : a p = x := funext (fun i => congrArg Subtype.val (hσp i))
  have haq : a q = y := funext (fun i => congrArg Subtype.val (hσq i))
  refine ⟨?_, E, hE, ?_, ?_⟩
  · intro h
    let i := Classical.choice (inferInstance : Nonempty ι)
    exact hxy i (congrFun h i)
  · exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hap⟩
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, haq⟩

theorem pi_shadow_diameter_two_uniform (hr : 3 ≤ r)
    (H : ∀ i, RGraph r (W i)) (hcover : ∀ i, (H i).TwoCovered)
    (hedges : ∀ i, (H i).edges.Nonempty) (x y : ∀ i, W i) :
    ∃ z, (pi H).ShadowAdj x z ∧ (pi H).ShadowAdj z y := by
  classical
  choose z hzx hzy using fun i =>
    exists_vertex_ne_pair_of_edge_uniform hr (hedges i) (x i) (y i)
  exact ⟨z, pi_shadowAdj_of_coordinatewise (by omega) H hcover (fun i => (hzx i).symm),
    pi_shadowAdj_of_coordinatewise (by omega) H hcover hzy⟩

theorem pi_shadowConnected_uniform (hr : 3 ≤ r)
    (H : ∀ i, RGraph r (W i)) (hcover : ∀ i, (H i).TwoCovered)
    (hedges : ∀ i, (H i).edges.Nonempty) : (pi H).ShadowConnected := by
  intro x y
  obtain ⟨z, hxz, hzy⟩ := pi_shadow_diameter_two_uniform hr H hcover hedges x y
  exact (Relation.ReflTransGen.single hxz).trans (Relation.ReflTransGen.single hzy)

end SingleSpectrum.RGraph
