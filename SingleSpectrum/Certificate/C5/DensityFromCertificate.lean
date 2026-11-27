/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.ScoreExpectation
public import SingleSpectrum.Turan.FlagCertificate

/-! # From the finite C5 certificate to the ordinary density bound

This module performs the exact normalization of the integer certificate.
Its sole finite premise is the pointwise `CertifiedBound` statement on
ordinary C5-free hypergraphs with six vertices. The independent-sampling
and ordinary-density arguments are fully supplied by the preceding modules.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph

/-- The precise six-vertex certificate implies the rational ordinary Turán
upper bound `479/1000`. -/
theorem turanDensity_le_of_certifiedBound
    (hfinite : ∀ H : RGraph 3 (Fin 6), tightFiveCycle.Free H → CertifiedBound (encodeSix H)) :
    tightFiveCycle.turanDensity ≤ (479 : ℝ) / 1000 := by
  refine turanDensity_le_of_finite_score_certificate
    (F := tightFiveCycle) (I := Fin 6) (by decide +kernel)
    (fun H => (codeScore (encodeSix H) : ℝ))
    (c := 216000000) (d := (479 : ℝ) / 1000)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro n G x hx
    exact expected_codeScore_nonneg G hx
  · intro H hH
    have h := hfinite H hH
    unfold CertifiedBound totalScore at h
    have hcard : edgeCount (encodeSix H) = H.edges.card := by
      rw [edgeCount_eq_card]
      exact congrArg (fun G : RGraph 3 (Fin 6) => G.edges.card)
        (encodingSix.decode_encode H)
    rw [hcard] at h
    have hreal : (216000000 : ℝ) * (H.edges.card : ℝ) +
        (codeScore (encodeSix H) : ℝ) ≤ 2069280000 := by exact_mod_cast h
    have hchoose : Nat.choose 6 3 = 20 := by decide +kernel
    convert hreal using 1
    norm_num [hchoose]

/-- The numerical cutoff needed by the higher-uniformity transfer is a
strict consequence of the stronger rational certificate bound. -/
theorem turanDensity_lt_twelve_twentyFive_of_certifiedBound
    (hfinite : ∀ H : RGraph 3 (Fin 6), tightFiveCycle.Free H → CertifiedBound (encodeSix H)) :
    tightFiveCycle.turanDensity < (12 : ℝ) / 25 :=
  (turanDensity_le_of_certifiedBound hfinite).trans_lt (by norm_num)

end SingleSpectrum.C5Certificate
