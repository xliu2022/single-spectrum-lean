/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.SmallConfigurations
public import SingleSpectrum.Lagrangian.Sampling
public import SingleSpectrum.Turan.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A weighted one-third bound for the three-edge four-vertex hypergraph

If `J={012,013,023}` has no homomorphism into a 3-graph `H`, then the three
pair-neighborhoods of each edge are disjoint.  Weighted Cauchy--Schwarz and
a second-moment count prove `H.lagrangian ≤ 1/3`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered notation for membership of the underlying unordered triple. -/
def tripleAdjacent (H : RGraph 3 V) (a b c : V) : Prop := {a, b, c} ∈ H.edges

instance (H : RGraph 3 V) (a b c : V) : Decidable (H.tripleAdjacent a b c) :=
  inferInstanceAs (Decidable ({a, b, c} ∈ H.edges))

omit [Fintype V] in
theorem tripleAdjacent_swap_left (H : RGraph 3 V) (a b c : V) :
    H.tripleAdjacent a b c ↔ H.tripleAdjacent b a c := by
  simp only [tripleAdjacent, Finset.insert_comm]

omit [Fintype V] in
theorem tripleAdjacent_swap_right (H : RGraph 3 V) (a b c : V) :
    H.tripleAdjacent a b c ↔ H.tripleAdjacent a c b := by
  simp only [tripleAdjacent, Finset.pair_comm]

/-- The weighted neighborhood of an ordered pair. -/
def pairNeighborhoodMass (H : RGraph 3 V) (x : V → ℝ) (a b : V) : ℝ :=
  ∑ c, if H.tripleAdjacent a b c then x c else 0

def tripleWeightedSum (H : RGraph 3 V) (x : V → ℝ) (g : V → V → V → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, if H.tripleAdjacent a b c then x a * x b * x c * g a b c else 0

def pairSecondMoment (H : RGraph 3 V) (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * x b * (H.pairNeighborhoodMass x a b) ^ 2

theorem pairNeighborhoodMass_nonneg (H : RGraph 3 V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (a b : V) : 0 ≤ H.pairNeighborhoodMass x a b := by
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact hx c
  · exact le_refl 0

omit [Fintype V] in
theorem no_rootedJ_configuration {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) {a b c d : V}
    (h1 : H.tripleAdjacent a b c) (h2 : H.tripleAdjacent a b d)
    (h3 : H.tripleAdjacent a c d) : False := by
  apply hJ
  refine ⟨{ toFun := ![a, b, c, d], map_edge := ?_ }⟩
  intro e he
  simp only [rootedJ, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · simpa [tripleAdjacent] using h1
  · simpa [tripleAdjacent] using h2
  · simpa [tripleAdjacent] using h3

omit [Fintype V] in
theorem edge_pair_neighborhoods_disjoint {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) {a b c : V} (he : H.tripleAdjacent a b c)
    (d : V) :
    ¬ (H.tripleAdjacent a b d ∧ H.tripleAdjacent a c d) ∧
    ¬ (H.tripleAdjacent a b d ∧ H.tripleAdjacent b c d) ∧
    ¬ (H.tripleAdjacent a c d ∧ H.tripleAdjacent b c d) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact no_rootedJ_configuration hJ he h1 h2
  constructor
  · rintro ⟨h1, h2⟩
    exact no_rootedJ_configuration hJ
      ((H.tripleAdjacent_swap_left a b c).mp he)
      ((H.tripleAdjacent_swap_left a b d).mp h1) h2
  · rintro ⟨h1, h2⟩
    have he' : H.tripleAdjacent c a b := by
      exact (H.tripleAdjacent_swap_left a c b).mp
        ((H.tripleAdjacent_swap_right a b c).mp he)
    exact no_rootedJ_configuration hJ he'
      ((H.tripleAdjacent_swap_left a c d).mp h1)
      ((H.tripleAdjacent_swap_left b c d).mp h2)

theorem edge_pairNeighborhoodMass_sum_le_one {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {a b c : V} (he : H.tripleAdjacent a b c) :
    H.pairNeighborhoodMass x a b + H.pairNeighborhoodMass x a c +
      H.pairNeighborhoodMass x b c ≤ 1 := by
  unfold pairNeighborhoodMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    (∑ d, ((if H.tripleAdjacent a b d then x d else 0) +
        (if H.tripleAdjacent a c d then x d else 0) +
        (if H.tripleAdjacent b c d then x d else 0))) ≤ ∑ d, x d := by
      apply Finset.sum_le_sum
      intro d _
      obtain ⟨h12, h13, h23⟩ := edge_pair_neighborhoods_disjoint hJ he d
      by_cases h1 : H.tripleAdjacent a b d
      · have h2 : ¬ H.tripleAdjacent a c d := fun h => h12 ⟨h1, h⟩
        have h3 : ¬ H.tripleAdjacent b c d := fun h => h13 ⟨h1, h⟩
        simp [h1, h2, h3]
      · by_cases h2 : H.tripleAdjacent a c d
        · have h3 : ¬ H.tripleAdjacent b c d := fun h => h23 ⟨h2, h⟩
          simp [h1, h2, h3]
        · by_cases h3 : H.tripleAdjacent b c d
          · simp [h1, h2, h3]
          · simpa [h1, h2, h3] using hx.1 d
    _ = 1 := hx.2

theorem tripleWeightedSum_add (H : RGraph 3 V) (x : V → ℝ)
    (f g : V → V → V → ℝ) :
    H.tripleWeightedSum x (fun a b c => f a b c + g a b c) =
      H.tripleWeightedSum x f + H.tripleWeightedSum x g := by
  unfold tripleWeightedSum
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

theorem tripleWeightedSum_swap_left (H : RGraph 3 V) (x : V → ℝ)
    (g : V → V → V → ℝ) :
    H.tripleWeightedSum x (fun a b c => g b a c) = H.tripleWeightedSum x g := by
  unfold tripleWeightedSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [H.tripleAdjacent_swap_left b a c]
  split_ifs <;> ring

theorem tripleWeightedSum_swap_right (H : RGraph 3 V) (x : V → ℝ)
    (g : V → V → V → ℝ) :
    H.tripleWeightedSum x (fun a b c => g a c b) = H.tripleWeightedSum x g := by
  unfold tripleWeightedSum
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  simp only [H.tripleAdjacent_swap_right a c b]
  split_ifs <;> ring

theorem tripleWeightedSum_first_pair (H : RGraph 3 V) (x : V → ℝ) :
    H.tripleWeightedSum x (fun a b _ => H.pairNeighborhoodMass x a b) =
      H.pairSecondMoment x := by
  unfold tripleWeightedSum pairSecondMoment
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ c, if H.tripleAdjacent a b c then
        x a * x b * x c * H.pairNeighborhoodMass x a b else 0) =
      ∑ c, (x a * x b * H.pairNeighborhoodMass x a b) *
        (if H.tripleAdjacent a b c then x c else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> ring
    _ = (x a * x b * H.pairNeighborhoodMass x a b) * H.pairNeighborhoodMass x a b := by
      rw [← Finset.mul_sum]
      rfl
    _ = _ := by ring

theorem tripleWeightedSum_one (H : RGraph 3 V) (x : V → ℝ) :
    H.tripleWeightedSum x (fun _ _ _ => 1) = H.polynomial x := by
  rw [← H.edgeSampleMass_eq_polynomial]
  unfold tripleWeightedSum edgeSampleMass
  rw [← (Fin.consEquiv (fun _ : Fin 3 => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Fin.consEquiv (fun _ : Fin 2 => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [← (Fin.consEquiv (fun _ : Fin 1 => V)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp [tripleAdjacent, tupleRange_cons, sampleWeight, Fin.prod_univ_succ, mul_assoc,
    show tupleRange (default : Fin 0 → V) = ∅ by simp [tupleRange]]

theorem polynomial_eq_pairNeighborhoodMass (H : RGraph 3 V) (x : V → ℝ) :
    H.polynomial x = ∑ a, ∑ b, x a * x b * H.pairNeighborhoodMass x a b := by
  rw [← H.tripleWeightedSum_one]
  unfold tripleWeightedSum pairNeighborhoodMass
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

theorem tripleWeightedSum_mono (H : RGraph 3 V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {f g : V → V → V → ℝ}
    (hfg : ∀ a b c, H.tripleAdjacent a b c → f a b c ≤ g a b c) :
    H.tripleWeightedSum x f ≤ H.tripleWeightedSum x g := by
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro c _
  split_ifs with he
  · exact mul_le_mul_of_nonneg_left (hfg a b c he)
      (mul_nonneg (mul_nonneg (hx a) (hx b)) (hx c))
  · exact le_refl 0

/-- The edge-neighborhood disjointness controls the weighted second moment. -/
theorem three_mul_pairSecondMoment_le_polynomial {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    3 * H.pairSecondMoment x ≤ H.polynomial x := by
  have h13 : H.tripleWeightedSum x (fun a _ c => H.pairNeighborhoodMass x a c) =
      H.pairSecondMoment x :=
    (H.tripleWeightedSum_swap_right x (fun a b _ => H.pairNeighborhoodMass x a b)).trans
      (H.tripleWeightedSum_first_pair x)
  have h23 : H.tripleWeightedSum x (fun _ b c => H.pairNeighborhoodMass x b c) =
      H.pairSecondMoment x :=
    (H.tripleWeightedSum_swap_left x (fun a _ c => H.pairNeighborhoodMass x a c)).trans h13
  have hm := H.tripleWeightedSum_mono hx.1
    (f := fun a b c => H.pairNeighborhoodMass x a b + H.pairNeighborhoodMass x a c +
      H.pairNeighborhoodMass x b c)
    (g := fun _ _ _ => 1)
    (fun _ _ _ he => edge_pairNeighborhoodMass_sum_le_one hJ hx he)
  rw [H.tripleWeightedSum_add, H.tripleWeightedSum_add,
    H.tripleWeightedSum_first_pair, h13, h23, H.tripleWeightedSum_one] at hm
  linarith

/-- Weighted Cauchy--Schwarz: the first moment squared is at most the second
moment, since the total weight of all ordered pairs is one. -/
theorem polynomial_sq_le_pairSecondMoment (H : RGraph 3 V) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) :
    (H.polynomial x) ^ 2 ≤ H.pairSecondMoment x := by
  have hw : (∑ a, ∑ b, x a * x b) = 1 := by
    simp_rw [← Finset.mul_sum, hx.2, mul_one]
    exact hx.2
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s := (Finset.univ : Finset (V × V)))
    (r := fun p => x p.1 * x p.2 * H.pairNeighborhoodMass x p.1 p.2)
    (f := fun p => x p.1 * x p.2)
    (g := fun p => x p.1 * x p.2 * (H.pairNeighborhoodMass x p.1 p.2) ^ 2)
    (fun p _ => mul_nonneg (hx.1 p.1) (hx.1 p.2))
    (fun p _ => mul_nonneg (mul_nonneg (hx.1 p.1) (hx.1 p.2)) (sq_nonneg _))
    (fun p _ => by ring_nf; exact le_refl _)
  rw [H.polynomial_eq_pairNeighborhoodMass]
  simpa only [Fintype.sum_prod_type, hw, one_mul, pairSecondMoment] using hc

/-- The weighted one-third theorem for a target avoiding the actual three-edge
four-vertex graph as a homomorphism. -/
theorem polynomial_le_third_of_no_rootedJ_hom {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ 1 / 3 := by
  have h1 := three_mul_pairSecondMoment_le_polynomial hJ hx
  have h2 := H.polynomial_sq_le_pairSecondMoment hx
  have h0 := H.polynomial_nonneg hx.1
  nlinarith

theorem lagrangian_le_third_of_no_rootedJ_hom {H : RGraph 3 V}
    (hJ : ¬ Nonempty (Hom rootedJ H)) : H.lagrangian ≤ 1 / 3 := by
  cases isEmpty_or_nonempty V
  · simp
  · exact H.lagrangian_le fun _ hx => polynomial_le_third_of_no_rootedJ_hom hJ hx

/-- For `rootedJ`, every homomorphism is injective.  Thus the same result holds
for the ordinary non-induced forbidden-copy condition. -/
theorem lagrangian_le_third_of_rootedJ_free {H : RGraph 3 V}
    (hJ : Free rootedJ H) : H.lagrangian ≤ 1 / 3 := by
  apply lagrangian_le_third_of_no_rootedJ_hom
  rintro ⟨f⟩
  exact hJ ⟨f.toEmbedding rootedJ_twoCovered⟩

end SingleSpectrum.RGraph
