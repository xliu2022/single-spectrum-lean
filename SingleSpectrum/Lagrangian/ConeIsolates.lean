/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Isolates
public import SingleSpectrum.Lagrangian.Cone
public import SingleSpectrum.Analysis.SparseConeBounds
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Cone Lagrangians after adding isolated base vertices

This proves Lemma 3.5 using a convex combination of an old cone weighting
and the scalar star bound. The old base may be empty or carry zero weight.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open Finset Set Filter
open scoped BigOperators Topology

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

omit [Fintype V] [Fintype W] in
@[simp] theorem polynomial_addIsolates {r : ℕ} (H : RGraph r V) (x : V ⊕ W → ℝ) :
    (H.addIsolates W).polynomial x = H.polynomial (fun v => x (Sum.inl v)) :=
  H.polynomial_map _ x

theorem cone_addIsolates_polynomial_le (Q : RGraph 3 V)
    {x : Option (V ⊕ W) → ℝ} (hx : x ∈ probabilitySimplex (Option (V ⊕ W))) :
    (Q.addIsolates W).cone.polynomial x ≤ max (4 / 9) Q.cone.lagrangian := by
  let a := x none
  let u := ∑ v : V ⊕ W, x (some v)
  let m := ∑ v : V, x (some (Sum.inl v))
  have ha0 : 0 ≤ a := hx.1 none
  have hu0 : 0 ≤ u := Finset.sum_nonneg (fun v _ => hx.1 (some v))
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun v _ => hx.1 (some (Sum.inl v)))
  have ha : a = 1 - u := by
    have h := hx.2
    rw [Fintype.sum_option] at h
    dsimp only [a, u]
    linarith
  have hmu : m ≤ u := by
    dsimp only [u, m]
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun v _ => hx.1 (some (Sum.inr v))))
  have hstar : 3 * a * u ^ 2 ≤ 4 / 9 := by
    rw [ha]
    nlinarith [cubic_mass_le hu0]
  by_cases hm : m = 0
  · have hz : ∀ v : V, x (some (Sum.inl v)) = 0 := by
      intro v
      have hle := Finset.single_le_sum (fun w _ => hx.1 (some (Sum.inl w)))
        (Finset.mem_univ v)
      change x (some (Sum.inl v)) ≤ m at hle
      rw [hm] at hle
      exact le_antisymm hle (hx.1 _)
    have hp : Q.polynomial (fun v => x (some (Sum.inl v))) = 0 := by
      simp_rw [hz]
      exact Q.polynomial_zero (by decide)
    rw [polynomial_cone_sum_squares, polynomial_addIsolates, hp]
    have hsq : 0 ≤ ∑ v : V ⊕ W, (x (some v)) ^ 2 :=
      Finset.sum_nonneg (fun v _ => sq_nonneg _)
    have hdrop := mul_nonneg ha0 hsq
    change 0 + 3 * a * (u ^ 2 - ∑ v : V ⊕ W, (x (some v)) ^ 2) ≤ _
    have hle : 3 * a * (u ^ 2 - ∑ v : V ⊕ W, (x (some v)) ^ 2) ≤ 4 / 9 := by
      nlinarith
    simp only [zero_add]
    exact hle.trans (le_max_left _ _)
  · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
    have hupos : 0 < u := hmpos.trans_le hmu
    let β := m / u
    have hβ0 : 0 ≤ β := div_nonneg hm0 hu0
    have hβ1 : β ≤ 1 := (div_le_one hupos).mpr hmu
    have hmβ : m = β * u := by dsimp only [β]; field_simp
    let y : V → ℝ := fun v => x (some (Sum.inl v)) / m
    have hy : y ∈ probabilitySimplex V := by
      refine ⟨fun v => div_nonneg (hx.1 _) hm0, ?_⟩
      dsimp only [y]
      rw [← Finset.sum_div]
      exact div_self hm
    have hxy : (fun v : V => x (some (Sum.inl v))) = fun v => m * y v := by
      funext v
      dsimp only [y]
      field_simp
    let z : Option V → ℝ := fun v => Option.elim v a (fun v => u * y v)
    have hz : z ∈ probabilitySimplex (Option V) := by
      constructor
      · intro v
        cases v with
        | none => exact ha0
        | some v => exact mul_nonneg hu0 (hy.1 v)
      · rw [Fintype.sum_option]
        simp only [z, Option.elim_none, Option.elim_some]
        rw [← Finset.mul_sum, hy.2, mul_one, ha]
        ring
    have hsq : (∑ v : V, (x (some (Sum.inl v))) ^ 2) = m ^ 2 * ∑ v, (y v) ^ 2 := by
      calc
        _ = ∑ v, (m * y v) ^ 2 := Finset.sum_congr rfl (fun v _ => by rw [congrFun hxy v])
        _ = _ := by simp_rw [mul_pow]; rw [Finset.mul_sum]
    have hpoly : (Q.addIsolates W).cone.polynomial x =
        m ^ 3 * Q.polynomial y +
          3 * a * (u ^ 2 - (m ^ 2 * ∑ v, (y v) ^ 2 +
            ∑ w : W, (x (some (Sum.inr w))) ^ 2)) := by
      rw [polynomial_cone_sum_squares, polynomial_addIsolates, hxy, Q.polynomial_mul]
      rw [Fintype.sum_sum_type (f := fun v : V ⊕ W => (x (some v)) ^ 2), hsq]
    have hcomp : Q.cone.polynomial z = u ^ 3 * Q.polynomial y +
        3 * a * (u ^ 2 - u ^ 2 * ∑ v, (y v) ^ 2) := by
      rw [polynomial_cone_sum_squares]
      simp only [z, Option.elim_none, Option.elim_some]
      rw [Q.polynomial_mul, ← Finset.mul_sum, hy.2, mul_one]
      simp_rw [mul_pow]
      rw [← Finset.mul_sum]
    have hβpow : 0 ≤ β ^ 2 - β ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hβ1)]
    have hp0 : 0 ≤ Q.polynomial y := Q.polynomial_nonneg hy.1
    have hnewsq : 0 ≤ ∑ w : W, (x (some (Sum.inr w))) ^ 2 :=
      Finset.sum_nonneg (fun w _ => sq_nonneg _)
    have hgap : (1 - β ^ 2) * (3 * a * u ^ 2) + β ^ 2 * Q.cone.polynomial z -
        (Q.addIsolates W).cone.polynomial x =
        3 * a * (∑ w : W, (x (some (Sum.inr w))) ^ 2) +
          (β ^ 2 - β ^ 3) * u ^ 3 * Q.polynomial y := by
      rw [hpoly, hcomp, hmβ]
      ring
    have hgap0 : 0 ≤ 3 * a * (∑ w : W, (x (some (Sum.inr w))) ^ 2) +
        (β ^ 2 - β ^ 3) * u ^ 3 * Q.polynomial y := by positivity
    have hconvex : (Q.addIsolates W).cone.polynomial x ≤
        (1 - β ^ 2) * (3 * a * u ^ 2) + β ^ 2 * Q.cone.polynomial z := by linarith
    have ht := mul_le_mul_of_nonneg_left
      (hstar.trans (le_max_left (4 / 9) Q.cone.lagrangian))
      (show 0 ≤ 1 - β ^ 2 by nlinarith)
    have hc := mul_le_mul_of_nonneg_left
      ((Q.cone.polynomial_le_lagrangian hz).trans (le_max_right (4 / 9) _)) (sq_nonneg β)
    nlinarith

theorem cone_addIsolates_lagrangian_le (Q : RGraph 3 V) :
    (Q.addIsolates W).cone.lagrangian ≤ max (4 / 9) Q.cone.lagrangian :=
  (Q.addIsolates W).cone.lagrangian_le (fun _ hx => cone_addIsolates_polynomial_le Q hx)

theorem cone_lagrangian_le_addIsolates (Q : RGraph 3 V) :
    Q.cone.lagrangian ≤ (Q.addIsolates W).cone.lagrangian :=
  (Q.addIsolatesEmbedding W).cone.toHom.lagrangian_le

/-- Uniform base weights approach the star value as more isolates are added. -/
theorem cone_addIsolates_lagrangian_lower (Q : RGraph 3 V) (n : ℕ) :
    4 / 9 * (1 - 1 / ((n : ℝ) + 1)) ≤
      (Q.addIsolates (Fin (n + 1))).cone.lagrangian := by
  let k : ℝ := Fintype.card (V ⊕ Fin (n + 1))
  have hk : (n : ℝ) + 1 ≤ k := by
    dsimp only [k]
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (Fintype.card V) (α := ℝ)]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hkpos : 0 < k := hn.trans_le hk
  have hrec := one_div_le_one_div_of_le hn hk
  have hp := polynomial_coneTestWeight (Q.addIsolates (Fin (n + 1)))
  have he : 0 ≤ 16 * ((Q.addIsolates (Fin (n + 1))).edges.card : ℝ) / (9 * k ^ 3) := by
    positivity
  change (Q.addIsolates (Fin (n + 1))).cone.polynomial coneTestWeight =
    4 / 9 * (1 - 1 / k) +
      16 * ((Q.addIsolates (Fin (n + 1))).edges.card : ℝ) / (9 * k ^ 3) at hp
  have hle := (Q.addIsolates (Fin (n + 1))).cone.polynomial_le_lagrangian
    coneTestWeight_mem_simplex
  linarith

/-- Lemma 3.5, with the supremum taken over actual finite enlarged cones. -/
theorem sSup_cone_addIsolates_lagrangian (Q : RGraph 3 V) :
    sSup (Set.range (fun s : ℕ => (Q.addIsolates (Fin s)).cone.lagrangian)) =
      max (4 / 9) Q.cone.lagrangian := by
  let vals := Set.range (fun s : ℕ => (Q.addIsolates (Fin s)).cone.lagrangian)
  have hb : BddAbove vals := ⟨max (4 / 9) Q.cone.lagrangian, by
    rintro _ ⟨s, rfl⟩
    exact cone_addIsolates_lagrangian_le Q⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨s, rfl⟩
    exact cone_addIsolates_lagrangian_le Q
  · apply max_le
    · have hlim : Tendsto (fun n : ℕ => (4 : ℝ) / 9 * (1 - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (4 / 9)) := by
        have hr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub hr) :
          Tendsto (fun n : ℕ => (4 : ℝ) / 9 * (1 - 1 / ((n : ℝ) + 1)))
            atTop (𝓝 ((4 : ℝ) / 9 * (1 - 0))))
      apply le_of_tendsto' hlim
      intro n
      exact (cone_addIsolates_lagrangian_lower Q n).trans (le_csSup hb ⟨n + 1, rfl⟩)
    · exact (cone_lagrangian_le_addIsolates (W := Fin 0) Q).trans (le_csSup hb ⟨0, rfl⟩)

end SingleSpectrum.RGraph
