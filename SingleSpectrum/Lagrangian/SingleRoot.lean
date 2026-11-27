/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.JFree

/-!
# Weighted bounds for the link and deletion at a single root

The four-position certificate and finite sampling argument give the joint
bound for the link graph and the root-deleted 3-graph in Lemma 3.2.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No triple of `Q` contains two incident pairs of `G`. -/
def PairTripleCompatible (G : RGraph 2 V) (Q : RGraph 3 V) : Prop :=
  ∀ a b c, {a, b, c} ∈ Q.edges → ¬ ({a, b} ∈ G.edges ∧ {a, c} ∈ G.edges)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem four_point_triples_certificate :
    ∀ Q : ((Finset.univ : Finset (Fin 4)).powersetCard 3).powerset,
      Q.val.card ≤ 2 ∨ ∃ a : Fin 4,
        ∀ e : rootedJ.edges, e.val.image (fun v => a + v) ∈ Q.val := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem four_point_pair_triple_certificate :
    ∀ G : ((Finset.univ : Finset (Fin 4)).powersetCard 2).powerset,
      ∀ Q : ((Finset.univ : Finset (Fin 4)).powersetCard 3).powerset,
        Q.val.card ≤ 2 →
        (∀ a b c : Fin 4, {a, b, c} ∈ Q.val → ¬ ({a, b} ∈ G.val ∧ {a, c} ∈ G.val)) →
        2 * G.val.card + 3 * Q.val.card ≤ 12 := by
  decide

/-- Equation (3.5), checked over the 64 possible pair families and the 16
possible triple families on four positions. -/
theorem four_point_pair_triple_bound (G : RGraph 2 (Fin 4)) (Q : RGraph 3 (Fin 4))
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (hGQ : PairTripleCompatible G Q) :
    2 * G.edges.card + 3 * Q.edges.card ≤ 12 := by
  have hGmem : G.edges ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).powerset :=
    Finset.mem_powerset.mpr G.edges_subset_complete
  have hQmem : Q.edges ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 3).powerset :=
    Finset.mem_powerset.mpr Q.edges_subset_complete
  have hcard : Q.edges.card ≤ 2 := by
    rcases four_point_triples_certificate ⟨Q.edges, hQmem⟩ with h | ⟨a, ha⟩
    · exact h
    · exact (hQ ⟨{ toFun := fun v => a + v, map_edge := fun e he => ha ⟨e, he⟩ }⟩).elim
  exact four_point_pair_triple_certificate ⟨G.edges, hGmem⟩ ⟨Q.edges, hQmem⟩ hcard hGQ

omit [Fintype V] in
/-- Compatibility survives independent sampling, including repeated images. -/
theorem PairTripleCompatible.samplePullback {G : RGraph 2 V} {Q : RGraph 3 V}
    (hGQ : PairTripleCompatible G Q) {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → V) : PairTripleCompatible (G.samplePullback f) (Q.samplePullback f) := by
  intro a b c he hp
  have he' := (mem_samplePullback.mp he).2
  have hp1 := (mem_samplePullback.mp hp.1).2
  have hp2 := (mem_samplePullback.mp hp.2).2
  simp only [Finset.image_insert, Finset.image_singleton] at he' hp1 hp2
  exact hGQ (f a) (f b) (f c) he' ⟨hp1, hp2⟩

/-- The finite expectation of the four-position inequality is `g + q ≤ 1`. -/
theorem polynomial_add_le_one_of_pairTripleCompatible
    {G : RGraph 2 V} {Q : RGraph 3 V}
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (hGQ : PairTripleCompatible G Q)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    G.polynomial x + Q.polynomial x ≤ 1 := by
  have hs :
      (∑ f : Fin 4 → V, sampleWeight x f *
        (2 * ((G.samplePullback f).edges.card : ℝ) +
          3 * ((Q.samplePullback f).edges.card : ℝ))) ≤ 12 := by
    calc
      _ ≤ ∑ f : Fin 4 → V, sampleWeight x f * 12 := by
        apply Finset.sum_le_sum
        intro f _
        apply mul_le_mul_of_nonneg_left _ (sampleWeight_nonneg hx.1 f)
        have hf : ¬ Nonempty (Hom rootedJ (Q.samplePullback f)) := by
          rintro ⟨g⟩
          exact hQ ⟨(Q.sampleHom f).comp g⟩
        exact_mod_cast four_point_pair_triple_bound (G.samplePullback f) (Q.samplePullback f)
          hf (hGQ.samplePullback f)
      _ = 12 := by rw [← Finset.sum_mul, sum_sampleWeight_eq_one hx, one_mul]
  have hg := G.expected_sample_edges (I := Fin 4) hx
  have hq := Q.expected_sample_edges (I := Fin 4) hx
  have heq :
      (∑ f : Fin 4 → V, sampleWeight x f *
        (2 * ((G.samplePullback f).edges.card : ℝ) +
          3 * ((Q.samplePullback f).edges.card : ℝ))) =
        2 * (∑ f : Fin 4 → V, sampleWeight x f * ((G.samplePullback f).edges.card : ℝ)) +
        3 * (∑ f : Fin 4 → V, sampleWeight x f * ((Q.samplePullback f).edges.card : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [heq, hg, hq] at hs
  norm_num [Nat.choose] at hs
  linarith

/-- The two endpoint cubic estimates in the proof of Lemma 3.2. -/
theorem single_root_cubic_endpoints {z : ℝ} (hz : 0 ≤ z) :
    3 * (1 - z) * z ^ 2 ≤ 4 / 9 ∧
      2 * (1 - z) * z ^ 2 + z ^ 3 / 3 ≤ 32 / 75 := by
  constructor
  · have h := mul_nonneg (sq_nonneg (3 * z - 2)) (by linarith : 0 ≤ 3 * z + 1)
    nlinarith
  · have h := mul_nonneg (sq_nonneg (5 * z - 4)) (by linarith : 0 ≤ 5 * z + 2)
    nlinarith

/-- The weighted numerical conclusion once `g + q ≤ 1` and `q ≤ 1/3` are known. -/
theorem single_root_cubic_le {z g q : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 3) (hgq : g + q ≤ 1) :
    3 * g * (1 - z) * z ^ 2 + q * z ^ 3 ≤ 4 / 9 := by
  obtain ⟨h0, h1⟩ := single_root_cubic_endpoints hz0
  have h1' : 2 * (1 - z) * z ^ 2 + z ^ 3 / 3 ≤ 4 / 9 := h1.trans (by norm_num)
  have hmix := add_le_add
    (mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - 3 * q))
    (mul_le_mul_of_nonneg_left h1' (by linarith : 0 ≤ 3 * q))
  have hg := mul_le_mul_of_nonneg_right (show g ≤ 1 - q by linarith)
    (show 0 ≤ 3 * (1 - z) * z ^ 2 from
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg z))
  calc
    _ ≤ 3 * (1 - q) * (1 - z) * z ^ 2 + q * z ^ 3 := by nlinarith only [hg]
    _ = (1 - 3 * q) * (3 * (1 - z) * z ^ 2) +
        (3 * q) * (2 * (1 - z) * z ^ 2 + z ^ 3 / 3) := by ring
    _ ≤ (1 - 3 * q) * (4 / 9) + (3 * q) * (4 / 9) := hmix
    _ = 4 / 9 := by ring

omit [Fintype V] in
/-- Changing the weight of an isolated vertex does not change the polynomial. -/
theorem polynomial_update_of_isolated {r : ℕ} (H : RGraph r V) (x : V → ℝ)
    (a : V) (t : ℝ) (ha : ∀ e ∈ H.edges, a ∉ e) :
    H.polynomial (Function.update x a t) = H.polynomial x := by
  unfold polynomial
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.prod_congr rfl
  intro v hv
  have hne : v ≠ a := by intro h; subst v; exact ha e he hv
  simp [hne]

/-- Link and deletion contributions under an arbitrary probability weighting.
Normalization is derived here, including the case that the root has all mass. -/
theorem single_root_weighted_bound {G : RGraph 2 V} {Q : RGraph 3 V} (a : V)
    (hGa : ∀ e ∈ G.edges, a ∉ e) (hQa : ∀ e ∈ Q.edges, a ∉ e)
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (hGQ : PairTripleCompatible G Q)
    {x : V → ℝ} (hx : x ∈ probabilitySimplex V) :
    3 * x a * G.polynomial x + Q.polynomial x ≤ 4 / 9 := by
  let w : V → ℝ := Function.update x a 0
  let z : ℝ := 1 - x a
  have hw : ∀ v, 0 ≤ w v := by
    intro v
    by_cases h : v = a
    · simp [w, h]
    · simpa [w, h] using hx.1 v
  have hsum : (∑ v, w v) = z := by
    have he := Finset.sum_erase_add Finset.univ x (Finset.mem_univ a)
    simp only [w, Finset.sum_update_of_mem (Finset.mem_univ a),
      Finset.sdiff_singleton_eq_erase, zero_add]
    dsimp [z]
    linarith [hx.2]
  have hz0 : 0 ≤ z := by dsimp [z]; exact sub_nonneg.mpr (simplex_le_one hx a)
  have hz1 : z ≤ 1 := by dsimp [z]; linarith [hx.1 a]
  have hGw : G.polynomial w = G.polynomial x := G.polynomial_update_of_isolated x a 0 hGa
  have hQw : Q.polynomial w = Q.polynomial x := Q.polynomial_update_of_isolated x a 0 hQa
  rcases hz0.eq_or_lt with hz | hz
  · have hg := G.polynomial_le_sum_pow hw
    have hq := Q.polynomial_le_sum_pow hw
    rw [hsum, ← hz, hGw] at hg
    rw [hsum, ← hz, hQw] at hq
    norm_num at hg hq
    have hm := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 3 * x a from mul_nonneg (by norm_num) (hx.1 a)) hg
    linarith
  · let y : V → ℝ := fun v => w v / z
    have hy : y ∈ probabilitySimplex V := by
      refine ⟨fun v => div_nonneg (hw v) hz.le, ?_⟩
      simp only [y, ← Finset.sum_div, hsum, div_self hz.ne']
    have hwy : w = fun v => z * y v := by
      funext v
      dsimp [y]
      field_simp
    have hg : G.polynomial x = z ^ 2 * G.polynomial y := by
      rw [← hGw, hwy, G.polynomial_mul]
    have hq : Q.polynomial x = z ^ 3 * Q.polynomial y := by
      rw [← hQw, hwy, Q.polynomial_mul]
    have hb := single_root_cubic_le hz.le hz1 (Q.polynomial_nonneg hy.1)
      (polynomial_le_third_of_no_rootedJ_hom hQ hy)
      (polynomial_add_le_one_of_pairTripleCompatible hQ hGQ hy)
    have hxa : x a = 1 - z := by dsimp [z]; ring
    rw [hg, hq, hxa]
    nlinarith only [hb]

end SingleSpectrum.RGraph
