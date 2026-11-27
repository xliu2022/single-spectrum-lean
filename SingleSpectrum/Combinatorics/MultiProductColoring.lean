/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.IteratedComponentColoring
public import SingleSpectrum.Combinatorics.ColoringExtension
public import SingleSpectrum.Combinatorics.CycleColoring
public import SingleSpectrum.Hypergraph.ProductMaps

/-!
# Coordinate dependence for any positive number of factors

The combinatorial part of Proposition 5.4 is proved for actual categorical
products.  Universality of the cycle components is an explicit hypothesis;
no implication from a Lagrangian threshold is assumed implicitly.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

/-- If every product of cycle copies is monochromatic, enlarging the copies
through the cycle components makes the whole product monochromatic. -/
theorem all_pi_cycle_copy_products_mono_implies_constant
    {m : ℕ} (hm : 1 ≤ m) {V : Fin m → Type*} {C : Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nontrivial (V i)]
    (H : ∀ i, RGraph 3 (V i))
    (hcomp : ∀ i, (H i).CycleComponentsUniversal)
    (hno : ∀ i, (H i).NoIsolatedVertices) {f : (∀ i, V i) → C}
    (hf : (pi H).LegalColoring f)
    (hseed : ∀ (copies : ∀ i, Embedding tightFiveCycle (H i))
      (s t : Fin m → Fin 5),
      f (fun i => copies i (s i)) = f (fun i => copies i (t i))) :
    ∀ x y, f x = f y := by
  have : NeZero m := ⟨by omega⟩
  have h := monochromatic_cycle_products_extend m V H hcomp hno
    Unit (fun _ _ _ => True) (fun _ => ⟨(),(),trivial⟩)
    (fun p => f p.2)
    (fun _ _ _ _ hedges hcolor => hf.propagate_triple (triple_mem_pi hedges) hcolor)
    (fun copies _ _ s t => hseed copies s t)
  exact fun x y => h () () x y

/-- Every legal five-coloring of a positive finite product of two-covered
three-graphs with universal cycle components depends on one coordinate.
This is the full combinatorial conclusion of Proposition 5.4. -/
theorem legal_pi_product_depends_on_one_coordinate
    {m : ℕ} (hm : 1 ≤ m) {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nontrivial (V i)]
    (H : ∀ i, RGraph 3 (V i))
    (hcover : ∀ i, (H i).TwoCovered)
    (hcomp : ∀ i, (H i).CycleComponentsUniversal)
    {f : (∀ i, V i) → Fin 5} (hf : (pi H).LegalColoring f) :
    ∃ i : Fin m, ∃ g : V i → Fin 5, ∀ x, f x = g (x i) := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    have hno (i : Fin (n+1)) : (H i).NoIsolatedVertices :=
      (hcover i).noIsolatedVertices
    by_cases h : ∃ (copies : ∀ i, Embedding tightFiveCycle (H i))
        (s t : Fin (n+1) → Fin 5),
        f (fun i => copies i (s i)) ≠ f (fun i => copies i (t i))
    · obtain ⟨copies,s,t,hneq⟩ := h
      let G : Hom (tightCyclePower (n+1)) (pi H) :=
        piLift (fun i => (copies i).toHom.comp
          (piProjection (fun _ : Fin (n+1) => tightFiveCycle) i))
      let gC : (Fin (n+1) → Fin 5) → Fin 5 := fun s => f (fun i => copies i (s i))
      have hgC : (tightCyclePower (n+1)).LegalColoring gC := hf.comp G
      obtain ⟨i,σ,hσ⟩ := legal_tightCyclePower_is_projection (by omega) hgC ⟨s,t,hneq⟩
      let Y := pi (fun j : Fin n => H (i.succAbove j))
      let y₀ : ∀ j : Fin n, V (i.succAbove j) := fun j => copies (i.succAbove j) 0
      let fB : V i × (∀ j : Fin n, V (i.succAbove j)) → Fin 5 :=
        fun p => f (i.insertNth p.1 p.2)
      have hfB : ((H i).prod Y).LegalColoring fB := hf.comp (piInsertHom H i)
      have hY : Y.ShadowConnected := by
        by_cases hn : n = 0
        · subst n
          intro x y
          have hxy : x = y := Subsingleton.elim _ _
          subst y
          exact Relation.ReflTransGen.refl
        · have : NeZero n := ⟨hn⟩
          apply pi_shadowConnected _ (fun j => hcover (i.succAbove j))
          intro j
          obtain ⟨e,he,_⟩ := hno (i.succAbove j) (y₀ j)
          exact ⟨e,he⟩
      have hcopy_insert (a : Fin 5) :
          (fun k => copies k ((i.insertNth a (fun _ => 0) : Fin (n+1) → Fin 5) k)) =
            i.insertNth (copies i a) y₀ := by
        funext k
        refine Fin.succAboveCases i ?_ (fun j => ?_) k
        · simp
        · simp [y₀]
      have hform (a : Fin 5) : fB (copies i a,y₀) = σ a := by
        have hσa := hσ (i.insertNth a (fun _ => 0))
        simpa only [gC, hcopy_insert, Fin.insertNth_apply_same] using hσa
      have hinj : Function.Injective (fun a : Fin 5 => fB (copies i a,y₀)) := by
        intro a b hab
        apply σ.injective
        rw [← hform a, ← hform b]
        exact hab
      have hext := legal_prod_depends_on_first_coordinate hfB (hcover i) hY (copies i) y₀ hinj
      refine ⟨i,fun x => fB (x,y₀),?_⟩
      intro x
      simpa only [fB,Fin.insertNth_self_removeNth] using hext (x i) (i.removeNth x)
    · have hseed : ∀ (copies : ∀ i, Embedding tightFiveCycle (H i))
          (s t : Fin (n+1) → Fin 5),
          f (fun i => copies i (s i)) = f (fun i => copies i (t i)) := by
        intro copies s t
        by_contra hneq
        exact h ⟨copies,s,t,hneq⟩
      have hconstant := all_pi_cycle_copy_products_mono_implies_constant hm H hcomp hno hf hseed
      let x₀ : ∀ i, V i := fun i => Classical.choice (inferInstance : Nonempty (V i))
      exact ⟨0,fun _ => f x₀,fun x => hconstant x x₀⟩

end SingleSpectrum

namespace SingleSpectrum

open RGraph

/-- The same coordinate-dependence theorem with an arbitrary nonempty finite
index type, obtained by an actual reindexing homomorphism. -/
theorem legal_finite_product_depends_on_one_coordinate
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nontrivial (V i)] (H : ∀ i, RGraph 3 (V i))
    (hcover : ∀ i, (H i).TwoCovered)
    (hcomp : ∀ i, (H i).CycleComponentsUniversal)
    {f : (∀ i, V i) → Fin 5} (hf : (pi H).LegalColoring f) :
    ∃ i, ∃ g : V i → Fin 5, ∀ x, f x = g (x i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr inferInstance
  obtain ⟨k,g,hg⟩ := legal_pi_product_depends_on_one_coordinate hcard
    (fun k => H (e k)) (fun k => hcover (e k)) (fun k => hcomp (e k))
    (hf.comp (piReindexHom H e))
  refine ⟨e k,g,?_⟩
  intro x
  have h := hg ((Equiv.piCongrLeft V e).symm x)
  simpa only [piReindexHom_apply,Equiv.apply_symm_apply,Equiv.piCongrLeft_symm_apply] using h

end SingleSpectrum
