/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.CycleComponents
public import SingleSpectrum.Hypergraph.Shadow

/-!
# Monochromatic propagation through cycle components

This is the merging argument on pages 12--13 of Chen--Liu.  Universality of the
cycle-component relation is an explicit combinatorial hypothesis.  The separate
Lagrangian argument implying that hypothesis is not assumed to be proved here.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {U V C : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable {X : RGraph 3 U} {H : RGraph 3 V} {f : U × V → C}

/-- Every product with a tight-five-cycle copy is monochromatic, expressed by
equality of all its vertex colors. -/
def MonochromaticCycleProducts (H : RGraph 3 V) (f : U × V → C) : Prop :=
  ∀ (copy : RGraph.Embedding tightFiveCycle H) (x x' : U) (a b : Fin 5),
    f (x,copy a) = f (x',copy b)

/-- A nontrivial component relation identifies the colors of the entire two
columns, not only the colors within each row.  The equality alternative is
essential: isolated singleton components need not be monochromatic columns. -/
theorem cycleComponentRel_color_eq
    (hf : (X.prod H).LegalColoring f) (hX : X.NoIsolatedVertices)
    (hcycles : MonochromaticCycleProducts H f)
    {u v : V} (h : H.CycleComponentRel u v) :
    u = v ∨ ∀ x x' : U, f (x,u) = f (x',v) := by
  induction h with
  | refl u => exact Or.inl rfl
  | @symm u v h ih =>
    rcases ih with rfl | hcolor
    · exact Or.inl rfl
    · exact Or.inr (fun x x' => (hcolor x' x).symm)
  | @trans u v w h₁ h₂ ih₁ ih₂ =>
    rcases ih₁ with rfl | hcolor₁
    · exact ih₂
    rcases ih₂ with rfl | hcolor₂
    · exact Or.inr hcolor₁
    · exact Or.inr (fun x x' => (hcolor₁ x x).trans (hcolor₂ x x'))
  | cycle copy a b => exact Or.inr (fun x x' => hcycles copy x x' a b)
  | @edge u v w he h ih =>
    rcases ih with huv | hcolor
    · exact ((RGraph.triple_edge_distinct he).1 huv).elim
    right
    intro x x'
    obtain ⟨a, b, hXedge⟩ := hX.exists_triple x'
    have hXedge' : {a,b,x'} ∈ X.edges := by
      convert hXedge using 1
      ext z
      simp [or_comm, or_left_comm]
    have hprod := RGraph.triple_mem_prod hXedge' he
    have hw : f (x',w) = f (a,u) := hf.propagate_triple hprod (hcolor a b)
    exact (hcolor x b).trans ((hcolor a b).symm.trans hw.symm)

/-- If the cycle-component relation is universal and the second factor has at
least two vertices, all vertices of the product have the same color. -/
theorem universal_components_product_color_eq [Nontrivial V]
    (hf : (X.prod H).LegalColoring f) (hX : X.NoIsolatedVertices)
    (hcomponents : H.CycleComponentsUniversal)
    (hcycles : MonochromaticCycleProducts H f) (x x' : U) (u v : V) :
    f (x,u) = f (x',v) := by
  by_cases huv : u = v
  · subst v
    obtain ⟨w, hwu⟩ := exists_ne u
    have hrel := cycleComponentRel_color_eq hf hX hcycles (hcomponents u w)
    rcases hrel with huw | hcolor
    · exact (hwu huw.symm).elim
    · exact (hcolor x x).trans (hcolor x' x).symm
  · rcases cycleComponentRel_color_eq hf hX hcycles (hcomponents u v) with h | h
    · exact (huv h).elim
    · exact h x x'

/-- The monochromatic conclusion, allowing an empty first factor.  A color is
then chosen from the nonempty color type and the assertion is vacuous. -/
theorem universal_components_product_coloring_constant [Nontrivial V] [Nonempty C]
    (hf : (X.prod H).LegalColoring f) (hX : X.NoIsolatedVertices)
    (hcomponents : H.CycleComponentsUniversal)
    (hcycles : MonochromaticCycleProducts H f) :
    ∃ c : C, ∀ x y, f (x,y) = c := by
  classical
  by_cases hU : Nonempty U
  · let x₀ := Classical.choice hU
    let y₀ := Classical.choice (inferInstance : Nonempty V)
    exact ⟨f (x₀,y₀), fun x y =>
      universal_components_product_color_eq hf hX hcomponents hcycles x x₀ y y₀⟩
  · exact ⟨Classical.choice (inferInstance : Nonempty C),
      fun x _ => (hU ⟨x⟩).elim⟩

end SingleSpectrum
