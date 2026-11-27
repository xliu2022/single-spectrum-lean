/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.FlagSampling
public import SingleSpectrum.Turan.DensityBridge

/-! # Finite positive-kernel certificates for ordinary Turán density

The actual density identity turns a finite weighted sampling certificate
into an upper bound for the ordinary injective-copy Turán density. The
pointwise certificate is needed only on ordinary forbidden-free sample
graphs. No injectivity of the independent samples is required.
-/

@[expose] public section

namespace SingleSpectrum.RGraph
open scoped BigOperators

variable {r : ℕ} {V I : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I]

omit [Fintype V] in
/-- Independent pullbacks of a homomorphism-free host contain no injective
copy of the forbidden hypergraph. -/
theorem free_samplePullback_of_noHom {F : RGraph r V}
    {W : Type*} [DecidableEq W] {G : RGraph r W}
    (hG : ¬ Nonempty (Hom F G)) (f : I → W) : F.Free (G.samplePullback f) := by
  rintro ⟨e⟩
  exact hG ⟨(G.sampleHom f).comp e.toHom⟩

/-- A finite edge-count inequality plus a universally nonnegative expected
score yields a bound for the ordinary Turán density. -/
theorem turanDensity_le_of_finite_score_certificate {F : RGraph r V}
    (hF : F.edges.Nonempty) (score : RGraph r I → ℝ)
    {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hr : r ≤ Fintype.card I)
    (hs : ∀ (n : ℕ) (G : RGraph r (Fin n)) (x : Fin n → ℝ),
      x ∈ probabilitySimplex (Fin n) →
        0 ≤ ∑ f : I → Fin n, sampleWeight x f * score (G.samplePullback f))
    (hb : ∀ G : RGraph r I, F.Free G →
      c * (G.edges.card : ℝ) + score G ≤ c * ((Fintype.card I).choose r : ℝ) * d) :
    F.turanDensity ≤ d := by
  rw [turanDensity_eq_homAvoidingLagrangianSup hF]
  apply csSup_le (homAvoidingLagrangianValues_nonempty hF)
  rintro a ⟨n, G, hG, rfl⟩
  cases isEmpty_or_nonempty (Fin n)
  · simpa only [lagrangian_of_isEmpty] using hd
  · apply G.lagrangian_le
    intro x hx
    exact G.polynomial_le_of_sample_score_bound hx score hc hr (hs n G x hx)
      (fun f => hb (G.samplePullback f) (free_samplePullback_of_noHom hG f))

end SingleSpectrum.RGraph
