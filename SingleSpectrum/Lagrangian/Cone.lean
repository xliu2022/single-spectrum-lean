/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Cone
public import SingleSpectrum.Lagrangian.Basic
public import SingleSpectrum.Lagrangian.Stationarity
public import SingleSpectrum.Analysis.SymmetricSums
public import SingleSpectrum.Combinatorics.Deletion
public import Mathlib.Data.Nat.Choose.Cast

/-! # Cone polynomials and the dense-base lower bound

The witness weighting gives the apex mass `1/3` and divides mass `2/3`
uniformly among the base vertices. This proves equation (4.5) from the paper
for the actual finite hypergraph construction.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem prod_liftBaseEdge (e : Finset V) (x : Option V → ℝ) :
    (∏ v ∈ liftBaseEdge e, x v) = ∏ v ∈ e, x (some v) := by
  exact Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)

omit [Fintype V] in
theorem prod_apexEdge (e : Finset V) (x : Option V → ℝ) :
    (∏ v ∈ apexEdge e, x v) = x none * ∏ v ∈ e, x (some v) := by
  rw [apexEdge, Finset.prod_insert (none_not_mem_liftBaseEdge _), prod_liftBaseEdge]

theorem polynomial_cone (Q : RGraph 3 V) (x : Option V → ℝ) :
    Q.cone.polynomial x = Q.polynomial (fun v => x (some v)) +
      6 * x none * ∑ e ∈ Finset.univ.powersetCard 2, ∏ v ∈ e, x (some v) := by
  unfold polynomial cone
  dsimp only
  rw [Finset.sum_union (cone_edges_disjoint Q)]
  rw [Finset.sum_image (fun _ _ _ _ h => liftBaseEdge_injective h),
    Finset.sum_image (fun _ _ _ _ h => apexEdge_injective h)]
  simp_rw [prod_liftBaseEdge, prod_apexEdge]
  rw [← Finset.mul_sum]
  norm_num
  ring

theorem polynomial_cone_sum_squares (Q : RGraph 3 V) (x : Option V → ℝ) :
    Q.cone.polynomial x = Q.polynomial (fun v => x (some v)) +
      3 * x none * ((∑ v, x (some v)) ^ 2 - ∑ v, (x (some v)) ^ 2) := by
  rw [polynomial_cone]
  have h := two_mul_sum_pair_products (Finset.univ : Finset V) (fun v => x (some v))
  rw [← h]
  ring

theorem cone_apex_vertexCoefficient (Q : RGraph 3 V) (x : Option V → ℝ) :
    Q.cone.vertexCoefficient x none =
      ∑ e ∈ Finset.univ.powersetCard 2, ∏ v ∈ e, x (some v) := by
  unfold vertexCoefficient cone
  dsimp only
  rw [Finset.sum_union (cone_edges_disjoint Q),
    Finset.sum_image (fun _ _ _ _ h => liftBaseEdge_injective h),
    Finset.sum_image (fun _ _ _ _ h => apexEdge_injective h)]
  simp only [none_not_mem_liftBaseEdge, ite_false, Finset.sum_const_zero, zero_add,
    none_mem_apexEdge, ite_true]
  apply Finset.sum_congr rfl
  intro e _
  rw [apexEdge, Finset.erase_insert (none_not_mem_liftBaseEdge _), prod_liftBaseEdge]

/-- Equation (4.6), derived from stationarity at the positive apex. -/
theorem IsOptimal.cone_apex_equation {Q : RGraph 3 V} {x : Option V → ℝ}
    (hopt : Q.cone.IsOptimal x) (ha : 0 < x none) :
    Q.cone.lagrangian = (1 - x none) ^ 2 - ∑ v, (x (some v)) ^ 2 := by
  have hd := hopt.factorial_mul_vertexCoefficient ha
  rw [cone_apex_vertexCoefficient] at hd
  norm_num at hd
  have hs := two_mul_sum_pair_products (Finset.univ : Finset V) (fun v => x (some v))
  have hsum : (∑ v, x (some v)) = 1 - x none := by
    have h := hopt.1.2
    rw [Fintype.sum_option] at h
    linarith
  rw [hsum] at hs
  linarith

omit [Fintype V] in
/-- A homogeneous edge polynomial at a constant vector. -/
theorem polynomial_const {r : ℕ} (H : RGraph r V) (c : ℝ) :
    H.polynomial (fun _ => c) = (r.factorial : ℝ) * H.edges.card * c ^ r := by
  unfold polynomial
  have hs : (∑ e ∈ H.edges, ∏ _v ∈ e, c) = H.edges.card * c ^ r := by
    calc
      (∑ e ∈ H.edges, ∏ _v ∈ e, c) = ∑ _e ∈ H.edges, c ^ r := by
        apply Finset.sum_congr rfl
        intro e he
        simp [H.uniform e he]
      _ = _ := by simp
  rw [hs]
  ring

noncomputable def coneTestWeight : Option V → ℝ
  | none => 1 / 3
  | some _ => 2 / (3 * (Fintype.card V : ℝ))

omit [DecidableEq V] in
theorem coneTestWeight_mem_simplex [Nonempty V] :
    coneTestWeight (V := V) ∈ probabilitySimplex (Option V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro v
    cases v <;> simp only [coneTestWeight] <;> positivity
  · rw [Fintype.sum_option]
    simp [coneTestWeight]
    field_simp
    ring

theorem polynomial_coneTestWeight [Nonempty V] (Q : RGraph 3 V) :
    Q.cone.polynomial coneTestWeight =
      4 / 9 * (1 - 1 / (Fintype.card V : ℝ)) +
        16 * Q.edges.card / (9 * (Fintype.card V : ℝ) ^ 3) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [polynomial_cone]
  simp only [coneTestWeight]
  rw [polynomial_const]
  have hp : (∑ e ∈ (Finset.univ : Finset V).powersetCard 2,
      ∏ _v ∈ e, 2 / (3 * (Fintype.card V : ℝ))) =
      ((Fintype.card V).choose 2 : ℝ) * (2 / (3 * (Fintype.card V : ℝ))) ^ 2 := by
    calc
      _ = ∑ _e ∈ (Finset.univ : Finset V).powersetCard 2,
          (2 / (3 * (Fintype.card V : ℝ))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [Finset.prod_const, (Finset.mem_powersetCard.mp he).2]
      _ = _ := by simp
  rw [hp, Nat.cast_choose_two]
  norm_num
  field_simp
  ring

/-- Equation (4.5): the density threshold for the base makes the cone exceed `4/9`. -/
theorem cone_lagrangian_lower_of_many_edges [Nonempty V] (Q : RGraph 3 V)
    (hQ : 5 * (Fintype.card V : ℝ) ^ 2 / 16 ≤ (Q.edges.card : ℝ)) :
    4 / 9 + 1 / (9 * (Fintype.card V : ℝ)) ≤ Q.cone.lagrangian := by
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpol := Q.cone.polynomial_le_lagrangian coneTestWeight_mem_simplex
  rw [polynomial_coneTestWeight] at hpol
  have hfrac := (div_le_div_iff_of_pos_right (by positivity :
    0 < 9 * (Fintype.card V : ℝ) ^ 3)).mpr (mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 16))
  have heq : 4 / 9 * (1 - 1 / (Fintype.card V : ℝ)) +
      16 * (5 * (Fintype.card V : ℝ) ^ 2 / 16) /
        (9 * (Fintype.card V : ℝ) ^ 3) =
      4 / 9 + 1 / (9 * (Fintype.card V : ℝ)) := by
    field_simp
    ring
  linarith

theorem cone_eraseEdge (Q : RGraph 3 V) (e : Finset V) :
    (Q.eraseEdge e).cone = Q.cone.eraseEdge (liftBaseEdge e) := by
  apply RGraph.ext
  change (Q.edges.erase e).image liftBaseEdge ∪
      (Finset.univ.powersetCard 2).image apexEdge =
    (Q.edges.image liftBaseEdge ∪ (Finset.univ.powersetCard 2).image apexEdge).erase
      (liftBaseEdge e)
  rw [Finset.erase_union_distrib, Finset.image_erase liftBaseEdge_injective]
  congr 1
  symm
  apply Finset.erase_eq_of_notMem
  intro h
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp h
  exact none_not_mem_liftBaseEdge e (hf ▸ none_mem_apexEdge f)

/-- Claim 4.3 with an arbitrary nonnegative bound for the optimal base weights. -/
theorem cone_lagrangian_sub_eraseEdge_le (Q : RGraph 3 V) {e : Finset V}
    (he : e ∈ Q.edges) {x : Option V → ℝ} {M : ℝ}
    (hx : x ∈ probabilitySimplex (Option V))
    (hopt : Q.cone.polynomial x = Q.cone.lagrangian)
    (hbase : ∀ v, x (some v) ≤ M) :
    Q.cone.lagrangian - (Q.eraseEdge e).cone.lagrangian ≤ 6 * M ^ 3 := by
  rw [cone_eraseEdge]
  have h := lagrangian_sub_eraseEdge_le
    ((mem_cone_liftBaseEdge Q e).mpr he) hx hopt
  rw [prod_liftBaseEdge] at h
  norm_num at h
  have hp : (∏ v ∈ e, x (some v)) ≤ M ^ 3 := by
    calc
      (∏ v ∈ e, x (some v)) ≤ ∏ _v ∈ e, M :=
        Finset.prod_le_prod₀ (fun v _ => hx.1 (some v)) (fun v _ => hbase v)
      _ = M ^ 3 := by simp [Q.uniform e he]
  linarith

/-- The elementary cubic maximum used for an edgeless base. -/
theorem apex_mass_cubic_le {a : ℝ} (ha1 : a ≤ 1) :
    3 * a * (1 - a) ^ 2 ≤ 4 / 9 := by
  have h : 0 ≤ (3 * a - 1) ^ 2 * (4 - 3 * a) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith

theorem cone_empty_lagrangian_le :
    (empty : RGraph 3 V).cone.lagrangian ≤ 4 / 9 := by
  apply lagrangian_le
  intro x hx
  rw [polynomial_cone, polynomial_empty, zero_add]
  have ha0 := hx.1 none
  have ha1 := simplex_le_one hx none
  have hsum : (∑ v : V, x (some v)) = 1 - x none := by
    have hh := hx.2
    rw [Fintype.sum_option] at hh
    linarith
  have hpair := (complete : RGraph 2 V).polynomial_le_sum_pow
    (fun v => hx.1 (some v))
  norm_num [polynomial, complete] at hpair
  rw [hsum] at hpair
  have hbound := mul_le_mul_of_nonneg_left hpair (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) ha0)
  have hmax := apex_mass_cubic_le ha1
  nlinarith

/-- The finite selection step behind (4.11), once the optimal-weight estimate
has been supplied. No random construction or local sparsity assertion is
assumed implicitly. -/
theorem exists_cone_subgraph_near_threshold (Q : RGraph 3 V) {t M : ℝ}
    (ht : (4 : ℝ) / 9 < t) (hstart : t ≤ Q.cone.lagrangian)
    (hweights : ∀ R : RGraph 3 V, R.edges ⊆ Q.edges → t ≤ R.cone.lagrangian →
      ∃ x ∈ probabilitySimplex (Option V),
        R.cone.polynomial x = R.cone.lagrangian ∧ ∀ v, x (some v) ≤ M) :
    ∃ R : RGraph 3 V, R.edges ⊆ Q.edges ∧
      t ≤ R.cone.lagrangian ∧ R.cone.lagrangian < t + 6 * M ^ 3 := by
  apply exists_subgraph_near_threshold Q (fun R => R.cone.lagrangian) t (6 * M ^ 3)
    (cone_empty_lagrangian_le.trans_lt ht) hstart
  intro R hR hRt e he
  obtain ⟨x, hx, hopt, hbase⟩ := hweights R hR hRt
  exact cone_lagrangian_sub_eraseEdge_le R he hx hopt hbase

end SingleSpectrum.RGraph
