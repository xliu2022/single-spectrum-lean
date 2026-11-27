/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RepresentativeBounds
public import SingleSpectrum.Certificate.C5.RootCheck
public import SingleSpectrum.Certificate.C5.ExtensionChecks
public import SingleSpectrum.Certificate.C5.Coverage
public import SingleSpectrum.Certificate.C5.DensityFromCertificate

/-! # The C5 density bound supplied by the exact finite certificate

This file can be checked only after every explicit finite verification
obligation and every semantic sampling lemma has been checked.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open RGraph

theorem finite_six_vertex_bound (H : RGraph 3 (Fin 6)) (hH : tightFiveCycle.Free H) :
    CertifiedBound (encodeSix H) := by
  apply bound_of_finite_checks representative_bounds rootReductions_valid
    extensionReductions_valid
  have hdec : decodeSix (encodeSix H) = H := encodingSix.decode_encode H
  rw [hdec]
  rintro ⟨f⟩
  exact hH ⟨f.toEmbedding tightFiveCycle_twoCovered⟩

end SingleSpectrum.C5Certificate

namespace SingleSpectrum

theorem tightFiveCycle_turanDensity_le :
    tightFiveCycle.turanDensity ≤ (479 : ℝ) / 1000 :=
  C5Certificate.turanDensity_le_of_certifiedBound C5Certificate.finite_six_vertex_bound

theorem tightFiveCycle_turanDensity_lt_twelve_twentyFive :
    tightFiveCycle.turanDensity < (12 : ℝ) / 25 :=
  C5Certificate.turanDensity_lt_twelve_twentyFive_of_certifiedBound
    C5Certificate.finite_six_vertex_bound

end SingleSpectrum
