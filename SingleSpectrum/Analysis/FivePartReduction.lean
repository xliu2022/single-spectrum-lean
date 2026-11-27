/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FivePart
public import SingleSpectrum.Analysis.PolynomialBounds

/-!
# Reduction of the actual five-part maximum to one variable

This file proves Lemma 6.1.  A four-variable sum-of-squares certificate bounds
the boundary.  Merging and then equalizing two coordinates shows that an
optimizer above the boundary value has its first four coordinates equal.
-/

@[expose] public section

namespace SingleSpectrum

open Set
open scoped BigOperators

/-- The five-part objective in scalar coordinates, with four equal input
coefficients. -/
def fivePartScalar (a t p q r s u : ℝ) : ℝ :=
  a * (p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3) + t * u ^ 3 +
    6 * (p*q*r + p*q*s + p*q*u + p*r*s + p*r*u + p*s*u +
      q*r*s + q*r*u + q*s*u + r*s*u)

theorem fivePartObjective_fourEqual (a t : ℝ) (x : Fin 5 → ℝ) :
    fivePartObjective (fourEqualInputs a t) x =
      fivePartScalar a t (x 0) (x 1) (x 2) (x 3) (x 4) := by
  simp [fivePartObjective, fourEqualInputs, thirdElementary,
    fivePartScalar, Fin.sum_univ_succ]
  ring

theorem fivePartObjective_vector (a t p q r s u : ℝ) :
    fivePartObjective (fourEqualInputs a t) ![p,q,r,s,u] =
      fivePartScalar a t p q r s u := by
  simpa using fivePartObjective_fourEqual a t ![p,q,r,s,u]

private def tripleVariance (x y z : ℝ) : ℝ :=
  (x-y)^2*z + (x-z)^2*y + (y-z)^2*x

private theorem tripleVariance_nonneg {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ tripleVariance x y z := by
  unfold tripleVariance
  positivity

/-- A rational sum-of-squares certificate for four weights. -/
theorem fourWeight_cubic_certificate (p q r s : ℝ) :
    (2/5 : ℝ) * (p+q+r+s)^3 - (2/5 : ℝ) * (p^3+q^3+r^3+s^3) -
      6*(p*q*r+p*q*s+p*r*s+q*r*s) =
    (3/5 : ℝ) * (tripleVariance p q r + tripleVariance p q s +
      tripleVariance p r s + tripleVariance q r s) := by
  unfold tripleVariance
  ring

/-- The constant-coefficient objective on four nonnegative weights is bounded
by its vertex value as soon as the coefficient is at least `2/5`. -/
theorem fourWeight_objective_le {M p q r s : ℝ}
    (hM : (2/5 : ℝ) ≤ M)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    M * (p^3+q^3+r^3+s^3) + 6*(p*q*r+p*q*s+p*r*s+q*r*s) ≤
      M * (p+q+r+s)^3 := by
  have hbase : 0 ≤ (2/5 : ℝ) * (p+q+r+s)^3 -
      (2/5 : ℝ) * (p^3+q^3+r^3+s^3) - 6*(p*q*r+p*q*s+p*r*s+q*r*s) := by
    rw [fourWeight_cubic_certificate]
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (add_nonneg (tripleVariance_nonneg hp hq hr)
        (tripleVariance_nonneg hp hq hs)) (tripleVariance_nonneg hp hr hs))
        (tripleVariance_nonneg hq hr hs))
  have hcubes : 0 ≤ (p+q+r+s)^3 - (p^3+q^3+r^3+s^3) := by
    ring_nf
    positivity
  have hm := mul_nonneg (sub_nonneg.mpr hM) hcubes
  nlinarith only [hbase, hm]

private theorem scalar_le_constant {a t M p q r s u : ℝ}
    (ha : a ≤ M) (ht : t ≤ M)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    fivePartScalar a t p q r s u ≤
      M * (p^3+q^3+r^3+s^3+u^3) +
        6*(p*q*r+p*q*s+p*q*u+p*r*s+p*r*u+p*s*u+q*r*s+q*r*u+q*s*u+r*s*u) := by
  have hc : 0 ≤ p^3+q^3+r^3+s^3 := by positivity
  have hm := mul_nonneg (sub_nonneg.mpr ha) hc
  have hm' := mul_nonneg (sub_nonneg.mpr ht) (pow_nonneg hu 3)
  unfold fivePartScalar
  nlinarith only [hm, hm']

/-- Every point on the boundary of the five-weight simplex is bounded by the
largest input coefficient, provided that coefficient is at least `2/5`. -/
theorem fivePartScalar_boundary_le {a t p q r s u : ℝ}
    (hM : (2/5 : ℝ) ≤ max a t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsum : p+q+r+s+u = 1)
    (hz : p=0 ∨ q=0 ∨ r=0 ∨ s=0 ∨ u=0) :
    fivePartScalar a t p q r s u ≤ max a t := by
  apply (scalar_le_constant (le_max_left a t) (le_max_right a t) hp hq hr hs hu).trans
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · have h := fourWeight_objective_le hM hq hr hs hu
    have he : q+r+s+u=1 := by linarith
    rw [he] at h
    convert h using 1 <;> ring
  · have h := fourWeight_objective_le hM hp hr hs hu
    have he : p+r+s+u=1 := by linarith
    rw [he] at h
    convert h using 1 <;> ring
  · have h := fourWeight_objective_le hM hp hq hs hu
    have he : p+q+s+u=1 := by linarith
    rw [he] at h
    convert h using 1 <;> ring
  · have h := fourWeight_objective_le hM hp hq hr hu
    have he : p+q+r+u=1 := by linarith
    rw [he] at h
    convert h using 1 <;> ring
  · have h := fourWeight_objective_le hM hp hq hr hs
    have he : p+q+r+s=1 := by linarith
    rw [he] at h
    convert h using 1 <;> ring

private theorem vector_mem_simplex {p q r s u : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsum : p+q+r+s+u = 1) :
    ![p,q,r,s,u] ∈ probabilitySimplex (Fin 5) := by
  constructor
  · intro i
    fin_cases i <;> simp [hp, hq, hr, hs, hu]
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum

theorem fivePartScalar_le_map {a t p q r s u : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsum : p+q+r+s+u = 1) :
    fivePartScalar a t p q r s u ≤ fivePartMap a t := by
  rw [← fivePartObjective_vector]
  exact objective_le_fivePart _ (vector_mem_simplex hp hq hr hs hu hsum)

theorem fivePartScalar_merge_difference (a t p q r s u : ℝ) :
    fivePartScalar a t p q r s u - fivePartScalar a t (p+q) 0 r s u =
      3*p*q*(2*(r+s+u)-a*(p+q)) := by
  unfold fivePartScalar
  ring

theorem fivePartScalar_equalize_difference (a t p q r s u : ℝ) :
    fivePartScalar a t ((p+q)/2) ((p+q)/2) r s u -
      fivePartScalar a t p q r s u =
      (3/4 : ℝ)*(p-q)^2*(2*(r+s+u)-a*(p+q)) := by
  unfold fivePartScalar
  ring

/-- At a maximum strictly above the boundary value, two coordinates with
coefficient `a` must agree.  The merge forces a positive splitting coefficient;
the average then forces the squared difference to vanish. -/
theorem fivePartScalar_first_two_equal {a t p q r s u : ℝ}
    (hM : (2/5 : ℝ) ≤ max a t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hsum : p+q+r+s+u = 1)
    (hmax : fivePartScalar a t p q r s u = fivePartMap a t)
    (hlarge : max a t < fivePartMap a t) : p = q := by
  have hboundary := fivePartScalar_boundary_le hM (add_nonneg hp hq)
    (le_refl (0 : ℝ)) hr hs hu (by linarith : p+q+0+r+s+u=1)
    (Or.inr (Or.inl rfl))
  let D := 2*(r+s+u)-a*(p+q)
  have hproduct : 0 < 3*p*q*D := by
    dsimp [D]
    rw [← fivePartScalar_merge_difference]
    linarith
  have hD : 0 < D := by
    by_contra h
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 3*p*q by positivity) (le_of_not_gt h)
    linarith
  have havg := fivePartScalar_le_map (a := a) (t := t)
    (show 0 ≤ (p+q)/2 by positivity) (show 0 ≤ (p+q)/2 by positivity)
    hr hs hu (by linarith : (p+q)/2+(p+q)/2+r+s+u=1)
  have hdiff : fivePartScalar a t ((p+q)/2) ((p+q)/2) r s u -
      fivePartScalar a t p q r s u = (3/4 : ℝ)*(p-q)^2*D :=
    fivePartScalar_equalize_difference a t p q r s u
  have hnonpos : (p-q)^2*D ≤ 0 := by nlinarith only [havg, hmax, hdiff]
  have hsq : (p-q)^2 ≤ 0 := by
    by_contra h
    exact (not_lt_of_ge hnonpos) (mul_pos (lt_of_not_ge h) hD)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

theorem fivePartScalar_equal_weights (a t u : ℝ) :
    fivePartScalar a t ((1-u)/4) ((1-u)/4) ((1-u)/4) ((1-u)/4) u =
      fivePartPolynomial a t u := by
  unfold fivePartScalar fivePartPolynomial
  ring

/-- Every one-variable candidate is realized by an actual probability vector
with its first four weights equal. -/
theorem polynomialMaximum_le_fivePartMap (a t : ℝ) :
    polynomialMaximum a t ≤ fivePartMap a t := by
  apply polynomialMaximum_le
  intro u hu
  rw [← fivePartScalar_equal_weights]
  have hw : 0 ≤ (1-u)/4 := by linarith [hu.2]
  exact fivePartScalar_le_map hw hw hw hw hu.1 (by ring)

theorem reducedFivePart_le_fivePartMap (a t : ℝ) :
    reducedFivePart a t ≤ fivePartMap a t := by
  exact max_le (le_fivePartMap_left a t) (polynomialMaximum_le_fivePartMap a t)

/-- The exact one-dimensional reduction holds whenever the largest input
coefficient is at least `2/5`, a slightly stronger domain than Lemma 6.1. -/
theorem fivePartMap_eq_reduced_of_max_ge_two_fifths {a t : ℝ}
    (hM : (2/5 : ℝ) ≤ max a t) : fivePartMap a t = reducedFivePart a t := by
  apply le_antisymm _ (reducedFivePart_le_fivePartMap a t)
  by_cases hlow : fivePartMap a t ≤ max a t
  · exact hlow.trans (max_le (le_max_left _ _)
      ((self_le_polynomialMaximum a t).trans (le_max_right _ _)))
  have hlarge : max a t < fivePartMap a t := lt_of_not_ge hlow
  obtain ⟨x, hx, hxmax⟩ := fivePart_exists (fourEqualInputs a t)
  have hsum : x 0+x 1+x 2+x 3+x 4=1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hx.2
  have hmax : fivePartScalar a t (x 0) (x 1) (x 2) (x 3) (x 4) = fivePartMap a t := by
    rw [← fivePartObjective_fourEqual]
    exact hxmax
  have h01 : x 0 = x 1 := fivePartScalar_first_two_equal hM
    (hx.1 0) (hx.1 1) (hx.1 2) (hx.1 3) (hx.1 4) hsum hmax hlarge
  have h02 : x 0 = x 2 := by
    apply fivePartScalar_first_two_equal hM
      (hx.1 0) (hx.1 2) (hx.1 1) (hx.1 3) (hx.1 4)
      (by linarith) _ hlarge
    calc
      _ = fivePartScalar a t (x 0) (x 1) (x 2) (x 3) (x 4) := by
        unfold fivePartScalar
        ring
      _ = _ := hmax
  have h03 : x 0 = x 3 := by
    apply fivePartScalar_first_two_equal hM
      (hx.1 0) (hx.1 3) (hx.1 1) (hx.1 2) (hx.1 4)
      (by linarith) _ hlarge
    calc
      _ = fivePartScalar a t (x 0) (x 1) (x 2) (x 3) (x 4) := by
        unfold fivePartScalar
        ring
      _ = _ := hmax
  have hw : x 0 = (1-x 4)/4 := by linarith
  rw [← h01, ← h02, ← h03, hw, fivePartScalar_equal_weights] at hmax
  rw [← hmax]
  exact (fivePartPolynomial_le_maximum a t
    ⟨hx.1 4, simplex_le_one hx 4⟩).trans (le_max_right _ _)

/-- Lemma 6.1, on a domain stronger than the paper needs: the lower bound on
`a` alone suffices for the reduction. -/
theorem fivePartMap_eq_reducedFivePart {a t : ℝ} (ha : (4 : ℝ)/9 ≤ a) :
    fivePartMap a t = reducedFivePart a t := by
  apply fivePartMap_eq_reduced_of_max_ge_two_fifths
  exact (by linarith : (2/5 : ℝ) ≤ a).trans (le_max_left _ _)

end SingleSpectrum
