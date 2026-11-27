/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.CliqueProduct
public import SingleSpectrum.Hypergraph.SmallConfigurations
public import SingleSpectrum.Hypergraph.LegalColoring

/-!
# Legal colorings of powers of the tight five-cycle

This file proves Lemma 5.1 of Chen--Liu.  A monochromatic edge of the complete
graph product forces every tuple to have that color.  The already proved
Greenwell--Lovász theorem then gives the coordinate-permutation classification.
-/

@[expose] public section

namespace SingleSpectrum

def tightCyclePower (m : ℕ) : RGraph 3 (Fin m → Fin 5) :=
  RGraph.pi (fun _ : Fin m => tightFiveCycle)

/-- The only implication of legal coloring needed by the propagation proof. -/
def CyclePowerPropagation {m : ℕ} {C : Type*}
    (f : (Fin m → Fin 5) → C) : Prop :=
  ∀ x y z, (∀ i, TightCycleTriple (x i) (y i) (z i)) →
    f x = f y → f z = f x

theorem legal_tightCyclePower_propagates {m : ℕ} [NeZero m] {C : Type*}
    {f : (Fin m → Fin 5) → C} (hf : (tightCyclePower m).LegalColoring f) :
    CyclePowerPropagation f := by
  intro x y z he hcolor
  exact hf.propagate_triple (RGraph.triple_mem_pi he) hcolor

/-- The normalized red-propagation argument: the two constant tuples `0` and
`1` generate every tuple by completing hyperedges. -/
theorem CyclePowerPropagation.constant_of_zero_one {m : ℕ} {C : Type*}
    {f : (Fin m → Fin 5) → C} (hf : CyclePowerPropagation f)
    (h01 : f (fun _ => 0) = f (fun _ => 1)) :
    ∀ x, f x = f (fun _ => 0) := by
  have hA (x : Fin m → Fin 5) (hx : ∀ i, x i = 2 ∨ x i = 4) :
      f x = f (fun _ => 0) :=
    hf (fun _ => 0) (fun _ => 1) x (fun i => tightCycle_zero_one (x i) (hx i)) h01
  have h4 : f (fun _ => 4) = f (fun _ => 0) := hA _ (fun _ => Or.inr rfl)
  have hB (x : Fin m → Fin 5) (hx : ∀ i, x i = 1 ∨ x i = 3) :
      f x = f (fun _ => 0) :=
    hf (fun _ => 0) (fun _ => 4) x (fun i => tightCycle_zero_four (x i) (hx i)) h4.symm
  intro x
  choose a b ha hb hedge using fun i => tightCycle_cover_by_two_palettes (x i)
  have hca := hA a ha
  have hcb := hB b hb
  exact (hf a b x hedge (hca.trans hcb.symm)).trans hca

/-- If two tuples disagree in every coordinate but have the same color,
coordinatewise cycle automorphisms reduce to the normalized propagation. -/
theorem CyclePowerPropagation.constant_of_adjacent_equal {m : ℕ} {C : Type*}
    {f : (Fin m → Fin 5) → C} (hf : CyclePowerPropagation f)
    {p q : Fin m → Fin 5} (hpq : ∀ i, p i ≠ q i) (hcolor : f p = f q) :
    ∀ x, f x = f p := by
  classical
  choose e he0 hedge hpres using fun i => tightCycle_pair_normalization (hpq i)
  let E : (Fin m → Fin 5) → (Fin m → Fin 5) := fun x i => e i (x i)
  let g : (Fin m → Fin 5) → C := fun x => f (E x)
  let w : Fin m → Fin 5 := fun i => e i 1
  have hw : f w = f p := hf p q w hedge hcolor
  have hE0 : E (fun _ => 0) = q := by
    funext i
    exact he0 i
  have hg : CyclePowerPropagation g := by
    intro x y z he hxy
    exact hf (E x) (E y) (E z) (fun i => hpres i _ _ _ (he i)) hxy
  have hg01 : g (fun _ => 0) = g (fun _ => 1) := by
    change f (E (fun _ => 0)) = f w
    rw [hE0]
    exact hcolor.symm.trans hw.symm
  have hgconst := hg.constant_of_zero_one hg01
  intro x
  let y : Fin m → Fin 5 := fun i => (e i).symm (x i)
  have hEy : E y = x := by
    funext i
    exact (e i).apply_symm_apply (x i)
  calc
    f x = g y := by change f x = f (E y); rw [hEy]
    _ = g (fun _ => 0) := hgconst y
    _ = f p := by change f (E (fun _ => 0)) = f p; rw [hE0]; exact hcolor.symm

/-- A nonconstant legal coloring of a tight-cycle power is a proper coloring
of the complete-graph product on the same vertex set. -/
theorem CyclePowerPropagation.proper_of_nonconstant {m : ℕ}
    {f : (Fin m → Fin 5) → Fin 5} (hf : CyclePowerPropagation f)
    (hnonconstant : ∃ x y, f x ≠ f y) : CliqueProductProperColoring f := by
  intro p q hpq hcolor
  have hconstant := hf.constant_of_adjacent_equal hpq hcolor
  obtain ⟨x, y, hxy⟩ := hnonconstant
  exact hxy ((hconstant x).trans (hconstant y).symm)

/-- Lemma 5.1: every nonconstant legal five-coloring of the actual categorical
product of `m` copies of the tight five-cycle is a coordinate projection
followed by a permutation of the five colors. -/
theorem legal_tightCyclePower_is_projection {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin m → Fin 5) → Fin 5} (hf : (tightCyclePower m).LegalColoring f)
    (hnonconstant : ∃ x y, f x ≠ f y) :
    ∃ i : Fin m, ∃ σ : Equiv.Perm (Fin 5), ∀ x, f x = σ (x i) := by
  have : NeZero m := ⟨by omega⟩
  exact cliqueProduct_coloring_is_projection (by decide)
    ((legal_tightCyclePower_propagates hf).proper_of_nonconstant hnonconstant)

theorem legal_tightCyclePower_constant_or_projection {m : ℕ} (hm : 1 ≤ m)
    {f : (Fin m → Fin 5) → Fin 5} (hf : (tightCyclePower m).LegalColoring f) :
    (∃ a, ∀ x, f x = a) ∨
      (∃ i : Fin m, ∃ σ : Equiv.Perm (Fin 5), ∀ x, f x = σ (x i)) := by
  by_cases h : ∃ x y, f x ≠ f y
  · exact Or.inr (legal_tightCyclePower_is_projection hm hf h)
  · left
    refine ⟨f (fun _ => 0), ?_⟩
    intro x
    by_contra hne
    exact h ⟨x, (fun _ => 0), hne⟩

/-- The collision-propagation core for a single cycle works for any color
type.  No bound on the number of available colors is used. -/
theorem legal_tightFiveCycle_constant_of_collision {C : Type*}
    {f : Fin 5 → C} (hf : tightFiveCycle.LegalColoring f)
    {a b : Fin 5} (hab : a ≠ b) (hcolor : f a = f b) :
    ∀ x, f x = f a := by
  let g : (Fin 1 → Fin 5) → C := fun x => f (x 0)
  have hg : (tightCyclePower 1).LegalColoring g :=
    hf.comp (RGraph.piProjection (fun _ : Fin 1 => tightFiveCycle) 0)
  have hprop := legal_tightCyclePower_propagates hg
  have hconstant := hprop.constant_of_adjacent_equal
    (p := fun _ => a) (q := fun _ => b) (fun _ => hab) hcolor
  intro x
  exact hconstant (fun _ => x)

/-- A legal coloring of the actual tight five-cycle by an arbitrary color
type is constant or injective.  This is the part-coloring dichotomy used when
substituting internal hypergraphs into a template. -/
theorem legal_tightFiveCycle_constant_or_injective {C : Type*}
    {f : Fin 5 → C} (hf : tightFiveCycle.LegalColoring f) :
    (∃ c : C, ∀ x, f x = c) ∨ Function.Injective f := by
  classical
  by_cases h : ∃ a b, a ≠ b ∧ f a = f b
  · obtain ⟨a,b,hab,hcolor⟩ := h
    exact Or.inl ⟨f a, legal_tightFiveCycle_constant_of_collision hf hab hcolor⟩
  · right
    intro a b hcolor
    by_contra hab
    exact h ⟨a,b,hab,hcolor⟩

end SingleSpectrum
