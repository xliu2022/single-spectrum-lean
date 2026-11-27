/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ComponentColoring
public import SingleSpectrum.Combinatorics.ColoringExtension
public import SingleSpectrum.Combinatorics.CycleColoring
public import SingleSpectrum.Hypergraph.ProductMaps

/-!
# Two-factor coordinate dependence

This is the binary combinatorial instance of Proposition 5.4, with universality
of the cycle components stated explicitly.  It combines the proved cycle
classification, column extension, and component merging arguments.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [Nontrivial V] [Nontrivial W]
variable {X : RGraph 3 V} {Y : RGraph 3 W} {f : V × W → Fin 5}

theorem all_cycle_copy_products_mono_implies_constant
    (hf : (X.prod Y).LegalColoring f) (hX : X.NoIsolatedVertices)
    (hCX : X.CycleComponentsUniversal) (hCY : Y.CycleComponentsUniversal)
    (hcopies : ∀ (cX : RGraph.Embedding tightFiveCycle X)
      (cY : RGraph.Embedding tightFiveCycle Y) (a b a' b' : Fin 5),
      f (cX a,cY b) = f (cX a',cY b')) :
    ∃ j : Fin 5, ∀ x y, f (x,y) = j := by
  have hcycles : MonochromaticCycleProducts Y f := by
    intro cY x x' a b
    let G : RGraph.Hom (tightFiveCycle.prod X) (X.prod Y) :=
      RGraph.prodLift (RGraph.prodSnd tightFiveCycle X)
        (cY.toHom.comp (RGraph.prodFst tightFiveCycle X))
    let g : Fin 5 × V → Fin 5 := fun p => f (p.2,cY p.1)
    have hg : (tightFiveCycle.prod X).LegalColoring g := hf.comp G
    have hsmall : tightFiveCycle.NoIsolatedVertices :=
      tightFiveCycle_twoCovered.noIsolatedVertices
    have hcopy : MonochromaticCycleProducts X g := by
      intro cX s t u v
      exact hcopies cX cY u s v t
    exact universal_components_product_color_eq hg hsmall hCX hcopy a b x x'
  exact universal_components_product_coloring_constant hf hX hCY hcycles

/-- Binary coordinate dependence from the explicit combinatorial hypotheses
needed in Proposition 5.4.  This does not assume any unproved implication from
a Lagrangian threshold to universal cycle components. -/
theorem legal_binary_product_depends_on_one_coordinate
    (hf : (X.prod Y).LegalColoring f) (hX : X.TwoCovered) (hY : Y.TwoCovered)
    (hCX : X.CycleComponentsUniversal) (hCY : Y.CycleComponentsUniversal) :
    (∃ g : V → Fin 5, ∀ x y, f (x,y) = g x) ∨
      (∃ g : W → Fin 5, ∀ x y, f (x,y) = g y) := by
  classical
  by_cases h : ∃ (cX : RGraph.Embedding tightFiveCycle X)
      (cY : RGraph.Embedding tightFiveCycle Y) (a b a' b' : Fin 5),
      f (cX a,cY b) ≠ f (cX a',cY b')
  · obtain ⟨cX, cY, a, b, a', b', hneq⟩ := h
    let G : RGraph.Hom (tightCyclePower 2) (X.prod Y) :=
      RGraph.prodLift
        (cX.toHom.comp (RGraph.piProjection (fun _ : Fin 2 => tightFiveCycle) 0))
        (cY.toHom.comp (RGraph.piProjection (fun _ : Fin 2 => tightFiveCycle) 1))
    let g : (Fin 2 → Fin 5) → Fin 5 := fun x => f (cX (x 0),cY (x 1))
    have hg : (tightCyclePower 2).LegalColoring g := hf.comp G
    have hnonconstant : ∃ x y, g x ≠ g y :=
      ⟨![a,b], ![a',b'], by simpa [g] using hneq⟩
    obtain ⟨i, σ, hσ⟩ := legal_tightCyclePower_is_projection (by decide) hg hnonconstant
    fin_cases i
    · have hform (u : Fin 5) : f (cX u,cY 0) = σ u := by
        simpa [g] using hσ ![u,0]
      have hinj : Function.Injective (fun u : Fin 5 => f (cX u,cY 0)) := by
        intro u v huv
        apply σ.injective
        rw [← hform u, ← hform v]
        exact huv
      have hext := legal_prod_depends_on_first_coordinate hf hX hY.shadowConnected cX (cY 0) hinj
      exact Or.inl ⟨fun x => f (x,cY 0), hext⟩
    · have hform (u : Fin 5) : f (cX 0,cY u) = σ u := by
        simpa [g] using hσ ![0,u]
      have hinj : Function.Injective (fun u : Fin 5 => f (cX 0,cY u)) := by
        intro u v huv
        apply σ.injective
        rw [← hform u, ← hform v]
        exact huv
      have hswap : (Y.prod X).LegalColoring (fun p => f (p.2,p.1)) :=
        hf.comp (RGraph.prodSwapHom Y X)
      have hext := legal_prod_depends_on_first_coordinate hswap hY hX.shadowConnected cY (cX 0) hinj
      exact Or.inr ⟨fun y => f (cX 0,y), fun x y => hext y x⟩
  · have hcopies : ∀ (cX : RGraph.Embedding tightFiveCycle X)
        (cY : RGraph.Embedding tightFiveCycle Y) (a b a' b' : Fin 5),
        f (cX a,cY b) = f (cX a',cY b') := by
      intro cX cY a b a' b'
      by_contra hneq
      exact h ⟨cX,cY,a,b,a',b',hneq⟩
    obtain ⟨j, hj⟩ := all_cycle_copy_products_mono_implies_constant hf hX.noIsolatedVertices
      hCX hCY hcopies
    exact Or.inl ⟨fun _ => j, hj⟩

end SingleSpectrum
