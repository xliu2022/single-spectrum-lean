/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Sampling
public import Mathlib.Data.Fin.Embedding

/-! # Weighted Mantel's theorem for finite two-graphs

The minimum optimal support is two-covered, so in uniformity two it is a
clique. A triangle-free support therefore has at most two vertices.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem TwoCovered.pair_mem {H : RGraph 2 V} (hH : H.TwoCovered)
    {a b : V} (hab : a ≠ b) : {a, b} ∈ H.edges := by
  obtain ⟨e, he, ha, hb⟩ := hH hab
  have hsub : ({a, b} : Finset V) ⊆ e := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha hb
  have heq : ({a, b} : Finset V) = e :=
    Finset.eq_of_subset_of_card_le hsub (by simp [H.uniform e he, hab])
  exact heq.symm ▸ he

variable [Fintype V]

theorem polynomial_two_eq_ordered_pairs (H : RGraph 2 V) (x : V → ℝ) :
    H.polynomial x = ∑ a, ∑ b, if {a, b} ∈ H.edges then x a * x b else 0 := by
  rw [← H.edgeSampleMass_eq_polynomial]
  unfold edgeSampleMass
  rw [← (Fin.consEquiv (fun _ : Fin 2 => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Fin.consEquiv (fun _ : Fin 1 => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp [tupleRange_cons, sampleWeight, Fin.prod_univ_succ,
    show tupleRange (default : Fin 0 → V) = ∅ by simp [tupleRange]]

theorem TwoCovered.triangle_hom_of_card_ge {H : RGraph 2 V} (hH : H.TwoCovered)
    (hcard : 3 ≤ Fintype.card V) : Nonempty (Hom (complete : RGraph 2 (Fin 3)) H) := by
  classical
  let f : Fin 3 ↪ V := (Fin.castLEEmb hcard).trans (Fintype.equivFin V).symm.toEmbedding
  refine ⟨⟨f, ?_⟩⟩
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (mem_complete.mp he)
  simpa only [Finset.image_insert, Finset.image_singleton] using hH.pair_mem (fun hh => hab (f.injective hh))

theorem complete_two_lagrangian_le_half :
    (complete : RGraph 2 (Fin 2)).lagrangian ≤ 1 / 2 := by
  apply lagrangian_le
  intro x hx
  have he : (complete : RGraph 2 (Fin 2)).edges = {{0, 1}} := by decide
  have hs : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  have hp : (complete : RGraph 2 (Fin 2)).polynomial x = 2 * x 0 * x 1 := by
    simp [polynomial, he, mul_assoc]
  rw [hp]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Weighted Mantel's theorem in the project's normalized Lagrangian convention. -/
theorem lagrangian_le_half_of_no_triangle {H : RGraph 2 V}
    (hH : ¬ Nonempty (Hom (complete : RGraph 2 (Fin 3)) H)) :
    H.lagrangian ≤ 1 / 2 := by
  classical
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    norm_num
  · obtain ⟨x, hx⟩ := H.exists_minimal_optimal
    let K := H.restrict (weightSupport x)
    have hcard : Fintype.card (weightSupport x) ≤ 2 := by
      by_contra hn
      obtain ⟨f⟩ := hx.restrict_twoCovered.triangle_hom_of_card_ge (by omega)
      exact hH ⟨(H.restrictEmbedding (weightSupport x)).toHom.comp f⟩
    let f : weightSupport x ↪ Fin 2 :=
      (Fintype.equivFin (weightSupport x)).toEmbedding.trans (Fin.castLEEmb hcard)
    have hmap : Hom K (complete : RGraph 2 (Fin 2)) := by
      refine ⟨f, ?_⟩
      intro e he
      apply mem_complete.mpr
      rw [Finset.card_image_of_injective _ f.injective]
      exact K.uniform e he
    rw [← hx.restrict_lagrangian]
    exact hmap.lagrangian_le.trans complete_two_lagrangian_le_half

theorem polynomial_le_mass_sq_half_of_no_triangle {H : RGraph 2 V}
    (hH : ¬ Nonempty (Hom (complete : RGraph 2 (Fin 3)) H))
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.polynomial x ≤ (∑ v, x v) ^ 2 / 2 := by
  calc
    H.polynomial x ≤ (∑ v, x v) ^ 2 * H.lagrangian :=
      H.polynomial_le_mass_pow_lagrangian (by decide) hx
    _ ≤ (∑ v, x v) ^ 2 * (1 / 2) :=
      mul_le_mul_of_nonneg_left (lagrangian_le_half_of_no_triangle hH) (sq_nonneg _)
    _ = _ := by ring

theorem triangle_hom_of_polynomial_gt_mass_sq_half {H : RGraph 2 V}
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hlarge : (∑ v, x v) ^ 2 / 2 < H.polynomial x) :
    Nonempty (Hom (complete : RGraph 2 (Fin 3)) H) := by
  by_contra hn
  exact (not_lt_of_ge (polynomial_le_mass_sq_half_of_no_triangle hn hx)) hlarge

end SingleSpectrum.RGraph
