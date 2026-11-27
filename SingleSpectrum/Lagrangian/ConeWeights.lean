/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.SparseCone
public import SingleSpectrum.Lagrangian.JFree
public import SingleSpectrum.Lagrangian.Restriction

/-! # Optimal base weights in locally sparse cones

The support and weighted-link estimates in Lemma 4.2 are proved for the
actual cone construction, retaining all original isolated vertices.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem LocallyAdmissible.no_rootedJ_hom {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) (hm : 4 ≤ m) : ¬ Nonempty (Hom rootedJ H) := by
  rintro ⟨f⟩
  have hf := rootedJ_twoCovered.injective f
  let s := Finset.univ.image f
  have hs : s.card = 4 := by simp [s, Finset.card_image_of_injective _ hf]
  have hsmall := hH.2 s (by omega) (by omega)
  have hsub : rootedJ.edges.image (fun e => e.image f) ⊆ (H.induce s).edges := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    refine mem_induce.mpr ⟨f.map_mem ha, ?_⟩
    exact Finset.image_subset_image (Finset.subset_univ a)
  have hthree : (rootedJ.edges.image (fun e => e.image f)).card = 3 := by
    rw [Finset.card_image_of_injective _ (Finset.image_injective hf)]
    decide
  have hle := Finset.card_le_card hsub
  omega

theorem LocallyAdmissible.lagrangian_le_third {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) (hm : 4 ≤ m) : H.lagrangian ≤ 1 / 3 :=
  lagrangian_le_third_of_no_rootedJ_hom (hH.no_rootedJ_hom hm)

theorem IsOptimal.cone_apex_pos {H : RGraph 3 V} {m : ℕ}
    (hH : H.LocallyAdmissible m) (hm : 4 ≤ m) {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (hd : 4 / 9 < H.cone.lagrangian) : 0 < x none := by
  by_contra hn
  have ha : x none = 0 := le_antisymm (le_of_not_gt hn) (hx.1.1 none)
  have hb : (fun v => x (some v)) ∈ probabilitySimplex V := by
    refine ⟨fun v => hx.1.1 (some v), ?_⟩
    have hsum := hx.1.2
    simpa [Fintype.sum_option, ha] using hsum
  have hp := (H.polynomial_le_lagrangian hb).trans (hH.lagrangian_le_third hm)
  have hpoly := hx.2
  rw [polynomial_cone_sum_squares, ha] at hpoly
  simp only [mul_zero, zero_mul, add_zero] at hpoly
  linarith

theorem sum_pairs_containing_vertex (u : V) (F : Finset V → ℝ) :
    (∑ p ∈ Finset.univ.powersetCard 2, if u ∈ p then F (p.erase u) else 0) =
      ∑ v ∈ Finset.univ.erase u, F {v} := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun v _ => {u, v})
  · intro v hv
    have hvu := (Finset.mem_erase.mp hv).1
    simp [Finset.mem_powersetCard, hvu.symm]
  · intro v hv w hw heq
    have hvu := (Finset.mem_erase.mp hv).1
    have hwu := (Finset.mem_erase.mp hw).1
    have hh := congrArg (fun p : Finset V => p.erase u) heq
    simpa [hvu.symm, hwu.symm] using hh
  · intro p hp
    obtain ⟨hp, hup⟩ := Finset.mem_filter.mp hp
    have hcard : (p.erase u).card = 1 := by
      rw [Finset.card_erase_of_mem hup, (Finset.mem_powersetCard.mp hp).2]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hvu : v ≠ u := by
      intro h
      have hvp : v ∈ p.erase u := by rw [hv]; simp
      exact (Finset.mem_erase.mp hvp).1 h
    refine ⟨v, by simp [hvu], ?_⟩
    rw [← hv, Finset.insert_erase hup]
  · intro v hv
    have hvu := (Finset.mem_erase.mp hv).1
    simp [hvu.symm]

theorem vertexCoefficient_complete_two (x : V → ℝ) (u : V) :
    (complete : RGraph 2 V).vertexCoefficient x u = (∑ v, x v) - x u := by
  unfold vertexCoefficient complete
  dsimp only
  rw [sum_pairs_containing_vertex u (fun p => ∏ v ∈ p, x v)]
  simp only [Finset.prod_singleton]
  exact Finset.sum_erase_eq_sub (Finset.mem_univ u)

theorem cone_base_vertexCoefficient (H : RGraph 3 V) (x : Option V → ℝ) (u : V) :
    H.cone.vertexCoefficient x (some u) = H.vertexCoefficient (fun v => x (some v)) u +
      x none * ((∑ v, x (some v)) - x (some u)) := by
  have herase (e : Finset V) :
      (liftBaseEdge e).erase (some u) = liftBaseEdge (e.erase u) := by
    ext v
    cases v <;> simp [liftBaseEdge]
  have haperase (e : Finset V) :
      (apexEdge e).erase (some u) = insert none (liftBaseEdge (e.erase u)) := by
    ext v
    cases v <;> simp [apexEdge, liftBaseEdge]
  have hb (e : Finset V) :
      (if some u ∈ liftBaseEdge e then ∏ v ∈ (liftBaseEdge e).erase (some u), x v else 0) =
        if u ∈ e then ∏ v ∈ e.erase u, x (some v) else 0 := by
    rw [herase, prod_liftBaseEdge]
    simp
  have ha (e : Finset V) :
      (if some u ∈ apexEdge e then ∏ v ∈ (apexEdge e).erase (some u), x v else 0) =
        x none * (if u ∈ e then ∏ v ∈ e.erase u, x (some v) else 0) := by
    rw [haperase, Finset.prod_insert (none_not_mem_liftBaseEdge _), prod_liftBaseEdge]
    simp [mul_ite]
  unfold vertexCoefficient cone
  dsimp only
  rw [Finset.sum_union (cone_edges_disjoint H),
    Finset.sum_image (fun _ _ _ _ h => liftBaseEdge_injective h),
    Finset.sum_image (fun _ _ _ _ h => apexEdge_injective h)]
  simp_rw [hb, ha]
  rw [← Finset.mul_sum]
  change H.vertexCoefficient (fun v => x (some v)) u +
    x none * (complete : RGraph 2 V).vertexCoefficient (fun v => x (some v)) u = _
  rw [vertexCoefficient_complete_two]
  rfl

/-- Zero extension on the base, retaining the apex weight. -/
noncomputable def extendConeWeight (s : Finset V) (y : Option s → ℝ) : Option V → ℝ
  | none => y none
  | some v => extendWeight s (fun u => y (some u)) v

theorem extendConeWeight_mem_simplex (s : Finset V) {y : Option s → ℝ}
    (hy : y ∈ probabilitySimplex (Option s)) :
    extendConeWeight s y ∈ probabilitySimplex (Option V) := by
  constructor
  · intro v
    cases v with
    | none => exact hy.1 none
    | some v => exact pushWeight_nonneg Subtype.val (fun u => hy.1 (some u)) v
  · rw [Fintype.sum_option]
    change y none + (∑ v, extendWeight s (fun u => y (some u)) v) = 1
    rw [sum_extendWeight]
    simpa only [Fintype.sum_option] using hy.2

theorem polynomial_cone_restrict_extend (H : RGraph 3 V) (s : Finset V)
    (y : Option s → ℝ) :
    (H.restrict s).cone.polynomial y = H.cone.polynomial (extendConeWeight s y) := by
  rw [polynomial_cone_sum_squares, polynomial_cone_sum_squares]
  change (H.restrict s).polynomial (fun u => y (some u)) +
      3 * y none * ((∑ u, y (some u)) ^ 2 - ∑ u, (y (some u)) ^ 2) =
    H.polynomial (extendWeight s (fun u => y (some u))) +
      3 * y none * ((∑ v, extendWeight s (fun u => y (some u)) v) ^ 2 -
        ∑ v, (extendWeight s (fun u => y (some u)) v) ^ 2)
  rw [polynomial_restrict, sum_extendWeight, sum_sq_extendWeight]

theorem cone_restrict_lagrangian_le (H : RGraph 3 V) (s : Finset V) :
    (H.restrict s).cone.lagrangian ≤ H.cone.lagrangian := by
  apply lagrangian_le
  intro y hy
  rw [polynomial_cone_restrict_extend]
  exact H.cone.polynomial_le_lagrangian (extendConeWeight_mem_simplex s hy)

/-- Restrict just the base to its positive support, keeping the apex. -/
noncomputable def restrictConeProbability (x : Option V → ℝ) :
    Option (weightSupport (fun v => x (some v))) → ℝ
  | none => x none
  | some v => x (some v.val)

theorem restrictConeProbability_mem_simplex {x : Option V → ℝ}
    (hx : x ∈ probabilitySimplex (Option V)) :
    restrictConeProbability x ∈ probabilitySimplex (Option (weightSupport (fun v => x (some v)))) := by
  constructor
  · intro v
    cases v with
    | none => exact hx.1 none
    | some v => exact hx.1 (some v.val)
  · rw [Fintype.sum_option]
    change x none + (∑ v, restrictProbability (fun v => x (some v)) v) = 1
    rw [sum_restrictProbability_of_nonneg (fun v => hx.1 (some v))]
    simpa only [Fintype.sum_option] using hx.2

theorem polynomial_restrictConeProbability (H : RGraph 3 V) {x : Option V → ℝ}
    (hx : x ∈ probabilitySimplex (Option V)) :
    (H.restrict (weightSupport (fun v => x (some v)))).cone.polynomial
      (restrictConeProbability x) = H.cone.polynomial x := by
  rw [polynomial_cone_restrict_extend]
  congr 1
  funext v
  cases v with
  | none => rfl
  | some v =>
    change extendWeight (weightSupport (fun v => x (some v)))
      (restrictProbability (fun v => x (some v))) v = x (some v)
    rw [extendWeight_restrictProbability_of_nonneg (fun v => hx.1 (some v))]

theorem IsOptimal.restrictConeProbability {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) :
    (H.restrict (weightSupport (fun v => x (some v)))).cone.IsOptimal
      (restrictConeProbability x) := by
  have hs := restrictConeProbability_mem_simplex hx.1
  refine ⟨hs, le_antisymm (polynomial_le_lagrangian _ hs) ?_⟩
  exact (cone_restrict_lagrangian_le H _).trans_eq
    (hx.2.symm.trans (polynomial_restrictConeProbability H hx.1).symm)

theorem IsOptimal.cone_restrict_support_lagrangian {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) :
    (H.restrict (weightSupport (fun v => x (some v)))).cone.lagrangian = H.cone.lagrangian := by
  rw [← hx.restrictConeProbability.2, polynomial_restrictConeProbability H hx.1, hx.2]

theorem IsOptimal.cone_base_sum {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) : (∑ v, x (some v)) = 1 - x none := by
  have h := hx.1.2
  rw [Fintype.sum_option] at h
  linarith

/-- The base derivative equation (4.7). -/
theorem IsOptimal.cone_base_equation {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) {v : V} (hv : 0 < x (some v)) :
    H.vertexCoefficient (fun v => x (some v)) v =
      H.cone.lagrangian / 2 - x none * (1 - x none) + x none * x (some v) := by
  have h := hx.factorial_mul_vertexCoefficient hv
  rw [cone_base_vertexCoefficient, hx.cone_base_sum] at h
  norm_num at h
  linarith

/-- The strict inequality (4.8). -/
theorem IsOptimal.cone_A_gt_quarter_squareMass {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (ha : 0 < x none) (hd : 4 / 9 < H.cone.lagrangian) :
    (∑ v, (x (some v)) ^ 2) / 4 <
      H.cone.lagrangian / 2 - x none * (1 - x none) := by
  have heq := hx.cone_apex_equation ha
  nlinarith [sq_nonneg ((1 - x none) - 2 / 3)]

theorem IsOptimal.cone_sum_base_coefficients {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (hpos : ∀ v, 0 < x (some v)) :
    (∑ v, H.vertexCoefficient (fun w => x (some w)) v) =
      (Fintype.card V : ℝ) * (H.cone.lagrangian / 2 - x none * (1 - x none)) +
        x none * (1 - x none) := by
  simp_rw [hx.cone_base_equation (hpos _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.cone_base_sum]
  simp
  ring

theorem IsOptimal.cone_sum_base_coefficients_le {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (ha : 0 < x none) (hc : H.CodegreeLe 2) :
    (∑ v, H.vertexCoefficient (fun w => x (some w)) v) ≤ H.cone.lagrangian := by
  have h := hc.sum_vertexCoefficient_le (fun v => hx.1.1 (some v))
  rwa [hx.cone_base_sum, ← hx.cone_apex_equation ha] at h

theorem IsOptimal.cone_base_squareMass_pos {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (ha : 0 < x none) (hd : 0 < H.cone.lagrangian) :
    0 < ∑ v, (x (some v)) ^ 2 := by
  by_contra hn
  have hσ : (∑ v, (x (some v)) ^ 2) = 0 :=
    le_antisymm (le_of_not_gt hn) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hz : ∀ v, x (some v) = 0 := by
    intro v
    have hsq : (x (some v)) ^ 2 ≤ ∑ w, (x (some w)) ^ 2 :=
      Finset.single_le_sum (f := fun w => (x (some w)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
    rw [hσ] at hsq
    nlinarith
  have hsum := hx.cone_base_sum
  have heq := hx.cone_apex_equation ha
  simp only [hz, Finset.sum_const_zero] at hsum
  rw [hσ, ← hsum] at heq
  nlinarith

/-- A positive base support at an optimum above `4 / 9` spans more than `s² / 48`
edges. This is (4.10), using the actual codegree Cauchy estimate. -/
theorem IsOptimal.cone_dense_base_edges {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (ha : 0 < x none) (hd : 4 / 9 < H.cone.lagrangian)
    (hc : H.CodegreeLe 2) (hpos : ∀ v, 0 < x (some v)) :
    (Fintype.card V : ℝ) ^ 2 / 48 < (H.edges.card : ℝ) := by
  let N : ℝ := Fintype.card V
  let σ : ℝ := ∑ v, (x (some v)) ^ 2
  let A : ℝ := H.cone.lagrangian / 2 - x none * (1 - x none)
  let L : ℝ := ∑ v, H.vertexCoefficient (fun w => x (some w)) v
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hσ : 0 < σ := hx.cone_base_squareMass_pos ha (by linarith)
  have hA : σ / 4 < A := hx.cone_A_gt_quarter_squareMass ha hd
  have ha1 := simplex_le_one hx.1 none
  have hsum : L = N * A + x none * (1 - x none) := hx.cone_sum_base_coefficients hpos
  have hz : 0 < 1 - x none := by
    have heq := hx.cone_apex_equation ha
    change H.cone.lagrangian = (1 - x none) ^ 2 - σ at heq
    nlinarith
  have hL : N * σ / 4 < L := by
    have hmul := mul_le_mul_of_nonneg_left hA.le hN
    have haz := mul_pos ha hz
    nlinarith
  have hcs := hc.sum_vertexCoefficient_sq_le (fun v => x (some v))
  change L ^ 2 ≤ 3 * (H.edges.card : ℝ) * σ ^ 2 at hcs
  have hsquare : (N * σ / 4) ^ 2 < L ^ 2 := by
    nlinarith [mul_nonneg hN hσ.le]
  have hprod : (N ^ 2 / 48) * σ ^ 2 < (H.edges.card : ℝ) * σ ^ 2 := by
    nlinarith
  exact lt_of_mul_lt_mul_right hprod (sq_nonneg _)

/-- On a positive base support of size above 96, every coordinate is below
`20 / s`; the final support-size argument will replace `s` by `δ n`. -/
theorem IsOptimal.cone_base_weight_lt_twenty_div_card {H : RGraph 3 V} {x : Option V → ℝ}
    (hx : H.cone.IsOptimal x) (ha : 0 < x none) (hd : 4 / 9 < H.cone.lagrangian)
    (hc : H.CodegreeLe 2) (hpos : ∀ v, 0 < x (some v))
    (hN : 96 < Fintype.card V) (v : V) :
    x (some v) < 20 / (Fintype.card V : ℝ) := by
  let N : ℝ := Fintype.card V
  let σ : ℝ := ∑ v, (x (some v)) ^ 2
  let A : ℝ := H.cone.lagrangian / 2 - x none * (1 - x none)
  have hN96 : (96 : ℝ) < N := by dsimp [N]; exact_mod_cast hN
  have hN0 : 0 < N := by linarith
  have hσ : 0 < σ := hx.cone_base_squareMass_pos ha (by linarith)
  have hA : σ / 4 < A := hx.cone_A_gt_quarter_squareMass ha hd
  have hA0 : 0 < A := by linarith
  have ha1 := simplex_le_one hx.1 none
  have hsum := hx.cone_sum_base_coefficients hpos
  have hupper := hx.cone_sum_base_coefficients_le ha hc
  have hd1 := H.cone.lagrangian_lt_one (by decide)
  have hNA : N * A < 1 := by
    have hnn := mul_nonneg ha.le (sub_nonneg.mpr ha1)
    change (∑ v, H.vertexCoefficient (fun w => x (some w)) v) =
      N * A + x none * (1 - x none) at hsum
    linarith
  have hA96 : A < 1 / 96 := by nlinarith
  have ha5 : 1 / 5 < x none := by
    have haza : x none * (1 - x none) ≤ x none := by nlinarith [sq_nonneg (x none)]
    dsimp only [A] at hA96
    linarith
  have hNσ : N * σ < 4 := by
    have hmul := mul_lt_mul_of_pos_left hA hN0
    nlinarith
  have hLi := hc.vertexCoefficient_le_sum_sq (fun w => x (some w)) v
  have hvi := hx.cone_base_equation (hpos v)
  change H.vertexCoefficient (fun w => x (some w)) v ≤ σ at hLi
  change H.vertexCoefficient (fun w => x (some w)) v = A + x none * x (some v) at hvi
  have hxi : x (some v) < 5 * σ := by nlinarith [hpos v]
  apply (lt_div_iff₀ hN0).mpr
  have hmul := mul_lt_mul_of_pos_left hxi hN0
  nlinarith

/-- Lemma 4.2 for the graph being weighted. The medium-size sparsity assumption
uses real cardinalities so that its cutoff need not be an integer. -/
theorem LocallyAdmissible.cone_optimal_base_weight_le {H : RGraph 3 V}
    (hH : H.LocallyAdmissible 96) {δ : ℝ} (hδ : 0 < δ)
    (hmedium : ∀ s : Finset V, 96 ≤ s.card →
      (s.card : ℝ) ≤ δ * (Fintype.card V : ℝ) →
      ((H.induce s).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48)
    {x : Option V → ℝ} (hx : H.cone.IsOptimal x) (hd : 4 / 9 < H.cone.lagrangian)
    (v : V) : x (some v) ≤ 20 / (δ * (Fintype.card V : ℝ)) := by
  let S := weightSupport (fun v => x (some v))
  let G := H.restrict S
  let y := restrictConeProbability x
  have hy : G.cone.IsOptimal y := hx.restrictConeProbability
  have hlag : G.cone.lagrangian = H.cone.lagrangian := hx.cone_restrict_support_lagrangian
  have hdG : 4 / 9 < G.cone.lagrangian := by rwa [hlag]
  have ha : 0 < y none := hx.cone_apex_pos hH (by decide) hd
  have hC : G.CodegreeLe 2 := hH.1.restrict S
  have hpos : ∀ u : S, 0 < y (some u) := by
    intro u
    change 0 < x (some u.val)
    exact (mem_weightSupport (x := fun v : V => x (some v))).mp u.property
  have hS96 : 96 < S.card := by
    by_contra hn
    have hSparse : G.Sparse := hH.sparse_restrict (le_of_not_gt hn)
    have hbound := hSparse.cone_lagrangian_le_four_ninths hC
    linarith
  have hDense : (S.card : ℝ) ^ 2 / 48 < (G.edges.card : ℝ) := by
    simpa only [Fintype.card_coe] using hy.cone_dense_base_edges ha hdG hC hpos
  have hSδ : δ * (Fintype.card V : ℝ) < (S.card : ℝ) := by
    by_contra hn
    have hbound := hmedium S (by omega) (le_of_not_gt hn)
    have hcard : G.edges.card = (H.induce S).edges.card := card_edges_restrict H S
    rw [← hcard] at hbound
    linarith
  have hn : 0 < Fintype.card V := by
    have hSN := Finset.card_le_univ S
    omega
  have hden : 0 < δ * (Fintype.card V : ℝ) := mul_pos hδ (by exact_mod_cast hn)
  have hdiv : 20 / (S.card : ℝ) ≤ 20 / (δ * (Fintype.card V : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) hden hSδ.le
  by_cases hv : 0 < x (some v)
  · let u : S := ⟨v, mem_weightSupport.mpr hv⟩
    have hweight := hy.cone_base_weight_lt_twenty_div_card ha hdG hC hpos
      (by simpa only [Fintype.card_coe] using hS96) u
    change x (some v) < 20 / (Fintype.card S : ℝ) at hweight
    rw [Fintype.card_coe] at hweight
    exact hweight.le.trans hdiv
  · exact (le_of_not_gt hv).trans (div_nonneg (by norm_num) hden.le)

/-- The paper's full subgraph formulation of Lemma 4.2; all ambient vertices,
including isolated vertices after deletion, are retained. -/
theorem cone_optimal_base_weight_le_of_subgraph {Q R : RGraph 3 V}
    (hQ : Q.LocallyAdmissible 96) {δ : ℝ} (hδ : 0 < δ)
    (hmedium : ∀ s : Finset V, 96 ≤ s.card →
      (s.card : ℝ) ≤ δ * (Fintype.card V : ℝ) →
      ((Q.induce s).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48)
    (hRQ : R.edges ⊆ Q.edges) {x : Option V → ℝ}
    (hx : R.cone.IsOptimal x) (hd : 4 / 9 < R.cone.lagrangian) (v : V) :
    x (some v) ≤ 20 / (δ * (Fintype.card V : ℝ)) := by
  apply (hQ.mono hRQ).cone_optimal_base_weight_le hδ (fun s hs hδs => ?_) hx hd v
  have hcard : (R.induce s).edges.card ≤ (Q.induce s).edges.card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hRQ)
  exact (show ((R.induce s).edges.card : ℝ) ≤ ((Q.induce s).edges.card : ℝ)
    by exact_mod_cast hcard).trans (hmedium s hs hδs)

/-- The edge-deletion selection step with the weight hypothesis discharged by
Lemma 4.2. Its error is explicitly `48000 / (δ³ n³)`. -/
theorem exists_cone_subgraph_near_threshold_of_locallyAdmissible (Q : RGraph 3 V)
    (hQ : Q.LocallyAdmissible 96) {δ : ℝ} (hδ : 0 < δ)
    (hmedium : ∀ s : Finset V, 96 ≤ s.card →
      (s.card : ℝ) ≤ δ * (Fintype.card V : ℝ) →
      ((Q.induce s).edges.card : ℝ) ≤ (s.card : ℝ) ^ 2 / 48)
    {t : ℝ} (ht : 4 / 9 < t) (hstart : t ≤ Q.cone.lagrangian) :
    ∃ R : RGraph 3 V, R.edges ⊆ Q.edges ∧ t ≤ R.cone.lagrangian ∧
      R.cone.lagrangian < t + 48000 / (δ ^ 3 * (Fintype.card V : ℝ) ^ 3) := by
  have h := exists_cone_subgraph_near_threshold Q
    (M := 20 / (δ * (Fintype.card V : ℝ))) ht hstart (by
      intro R hRQ hRt
      obtain ⟨x, hx, hopt⟩ := R.cone.exists_optimal
      refine ⟨x, hx, hopt, ?_⟩
      intro v
      exact cone_optimal_base_weight_le_of_subgraph hQ hδ hmedium hRQ
        ⟨hx, hopt⟩ (ht.trans_le hRt) v)
  have heps : 6 * (20 / (δ * (Fintype.card V : ℝ))) ^ 3 =
      48000 / (δ ^ 3 * (Fintype.card V : ℝ) ^ 3) := by
    rw [div_pow, mul_pow]
    ring
  simpa only [heps] using h

end SingleSpectrum.RGraph
