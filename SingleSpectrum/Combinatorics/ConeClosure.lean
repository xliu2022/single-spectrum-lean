/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ConeApex
public import SingleSpectrum.Combinatorics.ConeRestore
public import SingleSpectrum.Hypergraph.ProductMaps
public import SingleSpectrum.Lagrangian.ConeWeights
public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # Excluding products of large-Lagrangian factors from admissible cones

This completes the combinatorial argument of Theorem 3.1. The ordinary
Turán-density upper bound for `fourEdgeB` is an explicit parameter of the
product-exclusion theorem. The project supplies it by the unconditional
theorem `fourEdgeB_turanDensity_le` in `Turan.BFree`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {m : ℕ} [Nonempty (Fin m)]
variable {V : Fin m → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {H : ∀ i, RGraph 3 (V i)} {Q : RGraph 3 W}

/-- The two-covered form of the cone-product exclusion. It also covers a
single factor, so no separate one-factor argument is needed. -/
theorem cone_noHom_pi_of_large_twoCovered
    (hB : fourEdgeB.turanDensity ≤ 4 / 9) (hQ : Q.LocallyAdmissible 12)
    (hH : ∀ i, (H i).TwoCovered)
    (hlarge : ∀ i, max (4 / 9) Q.cone.lagrangian < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) Q.cone) := by
  classical
  rintro ⟨h⟩
  have hlarge' (i : Fin m) : 4 / 9 < (H i).lagrangian :=
    (le_max_left _ _).trans_lt (hlarge i)
  have hBmap (i : Fin m) : Nonempty (Hom fourEdgeB (H i)) := by
    by_contra hn
    have hb := (lagrangian_le_turanDensity_of_noHom hn).trans hB
    exact not_le_of_gt (hlarge' i) hb
  let φ : ∀ i, Hom fourEdgeB (H i) := fun i => Classical.choice (hBmap i)
  obtain ⟨roots, hroot⟩ := cone_exists_rootedJ_family_nonapex hH hlarge' h
  obtain ⟨i, a, _, hfiber⟩ := cone_apex_fiber_of_rootedJ_family hH
    (hQ.no_rootedJ_hom (by norm_num)) h roots hroot
  let maps : ∀ j, Hom ((H i).prod fourEdgeB) (H j) := fun j =>
    if hji : j = i then by subst j; exact prodFst (H i) fourEdgeB
    else (φ j).comp (prodSnd (H i) fourEdgeB)
  let lift := piLift maps
  let g : Hom ((H i).prod fourEdgeB) Q.cone := h.comp lift
  have havoid (v : V i) (hva : v ≠ a) (b : Fin 5) : g (v, b) ≠ none := by
    intro hg
    have hx := hfiber (lift (v, b)) hg
    have hcoord : (lift (v, b)) i = v := by
      change maps i (v, b) = v
      simp only [maps, dite_true]
      rfl
    exact hva (hcoord.symm.trans hx)
  exact not_le_of_gt (hlarge i) (lagrangian_le_of_productB_fiber hQ g a havoid)

/-- Minimal optimal supports remove the two-covered hypothesis from every
factor without changing any factor's Lagrangian. -/
theorem cone_noHom_pi_of_large
    (hB : fourEdgeB.turanDensity ≤ 4 / 9) (hQ : Q.LocallyAdmissible 12)
    (hlarge : ∀ i, max (4 / 9) Q.cone.lagrangian < (H i).lagrangian) :
    ¬ Nonempty (Hom (pi H) Q.cone) := by
  classical
  have hn (i : Fin m) : Nonempty (V i) := by
    cases isEmpty_or_nonempty (V i)
    · have hl := hlarge i
      rw [(H i).lagrangian_of_isEmpty] at hl
      have hm : (4 : ℝ) / 9 ≤ max (4 / 9) Q.cone.lagrangian := le_max_left _ _
      linarith
    · assumption
  let (i : Fin m) : Nonempty (V i) := hn i
  choose x hx using fun i => (H i).exists_minimal_optimal
  let K := fun i => (H i).restrict (weightSupport (x i))
  have hK (i : Fin m) : (K i).TwoCovered := (hx i).restrict_twoCovered
  have hKlarge (i : Fin m) : max (4 / 9) Q.cone.lagrangian < (K i).lagrangian := by
    simpa only [K, (hx i).restrict_lagrangian] using hlarge i
  let embed : Hom (pi K) (pi H) := piLift (fun i =>
    ((H i).restrictEmbedding (weightSupport (x i))).toHom.comp (piProjection K i))
  rintro ⟨h⟩
  exact cone_noHom_pi_of_large_twoCovered hB hQ hK hKlarge ⟨h.comp embed⟩

end SingleSpectrum.RGraph
