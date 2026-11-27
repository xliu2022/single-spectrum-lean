/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Shadow
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fin.VecNotation

/-!
# Grid propagation and coloring extension in uniformity at least four

This proves the grid observation and Lemma 7.4.  The color type is arbitrary;
the hypothesis that one column uses every color is stated as surjectivity.
No Lagrangian or unproved color-count inequality is needed here.
-/

@[expose] public section

namespace SingleSpectrum

/-- Every perfect matching in a grid is monochromatic or rainbow. -/
def GridLegalColoring {A B C : Type*} (f : A × B → C) : Prop :=
  ∀ σ : A ≃ B, (∀ a b, f (a,σ a) = f (b,σ b)) ∨
    Function.Injective (fun a => f (a,σ a))

/-- Extend two prescribed pairs to a bijection of finite sets of equal size. -/
theorem grid_exists_equiv_two_points {A B : Type*} [Fintype A] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) {a a' : A} {b b' : B}
    (ha : a ≠ a') (hb : b ≠ b') : ∃ σ : A ≃ B, σ a = b ∧ σ a' = b' := by
  classical
  let e : A ≃ B := Fintype.equivOfCardEq hcard
  have hfirst : Function.Injective ![e a,e a'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e.injective.eq_iff]
  have hsecond : Function.Injective ![b,b'] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair ![e a,e a'] ![b,b'] hfirst hsecond
  exact ⟨e.trans τ,by simpa using hτ 0,by simpa using hτ 1⟩

private theorem grid_exists_two_outside_pair {A : Type*} [Fintype A] [DecidableEq A]
    (hcard : 4 ≤ Fintype.card A) (a b : A) :
    ∃ u v : A, u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ u ≠ v := by
  let s : Finset A := Finset.univ \ {a,b}
  have hs : 2 ≤ s.card := by
    dsimp [s]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
    have hpair := Finset.card_le_two (a := a) (b := b)
    omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  obtain ⟨v,hv,hvu⟩ := Finset.exists_mem_ne (show 1 < s.card by omega) u
  have hu' : u ≠ a ∧ u ≠ b := by simpa [s] using hu
  have hv' : v ≠ a ∧ v ≠ b := by simpa [s] using hv
  exact ⟨u,v,hu'.1,hu'.2,hv'.1,hv'.2,hvu.symm⟩

/-- Two equal colors in different rows and columns force the entire grid to
be monochromatic when its side length is at least four. -/
theorem GridLegalColoring.constant_of_cross_collision
    {A B C : Type*} [Fintype A] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) (hfour : 4 ≤ Fintype.card A)
    {f : A × B → C} (hf : GridLegalColoring f)
    {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b')
    (hcolor : f (a,b) = f (a',b')) : ∀ u v, f (u,v) = f (a,b) := by
  classical
  obtain ⟨σ,hσa,hσa'⟩ := grid_exists_equiv_two_points hcard ha hb
  have hmono (u : A) : f (u,σ u) = f (a,b) := by
    rcases hf σ with hm | hr
    · simpa only [hσa] using hm u a
    · exact (ha (hr (by simpa only [hσa,hσa'] using hcolor))).elim
  intro u v
  let k := σ.symm v
  let τ := (Equiv.swap u k).trans σ
  have hτu : τ u = v := by simp [τ,k]
  have hτfixed (z : A) (hzu : z ≠ u) (hzk : z ≠ k) : τ z = σ z := by
    simp [τ,Equiv.swap_apply_of_ne_of_ne hzu hzk]
  obtain ⟨s,t,hsu,hsk,htu,htk,hst⟩ := grid_exists_two_outside_pair hfour u k
  have hs : f (s,τ s) = f (a,b) := by rw [hτfixed s hsu hsk]; exact hmono s
  have ht : f (t,τ t) = f (a,b) := by rw [hτfixed t htu htk]; exact hmono t
  rcases hf τ with hm | hr
  · rw [← hτu]
    exact (hm u s).trans hs
  · exact (hst (hr (hs.trans ht.symm))).elim

end SingleSpectrum

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V W C : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]
  {X : RGraph r V} {Y : RGraph r W}

/-- A bijection of two factor edges gives an actual product edge. -/
theorem matching_edge_prod {e : Finset V} {e' : Finset W}
    (he : e ∈ X.edges) (he' : e' ∈ Y.edges) (σ : e ≃ e') :
    (Finset.univ.image (fun a : e => (a.val,(σ a).val))) ∈ (X.prod Y).edges := by
  let f : e → V × W := fun a => (a.val,(σ a).val)
  have hfinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (congrArg Prod.fst hab)
  apply mem_prod.mpr
  constructor
  · rw [Finset.card_image_of_injective _ hfinj,Finset.card_univ,Fintype.card_coe,X.uniform e he]
  constructor
  · have himage : (Finset.univ.image (fun a : e => (a.val,(σ a).val))).image Prod.fst = e := by
      ext v
      simp
    rwa [himage]
  · have himage : (Finset.univ.image (fun a : e => (a.val,(σ a).val))).image Prod.snd = e' := by
      ext w
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨p,⟨a,rfl⟩,rfl⟩
        exact (σ a).property
      · intro hw
        obtain ⟨a,ha⟩ := σ.surjective ⟨w,hw⟩
        exact ⟨(a.val,(σ a).val),⟨a,rfl⟩,congrArg Subtype.val ha⟩
    rwa [himage]

theorem LegalColoring.grid {f : V × W → C} (hf : (X.prod Y).LegalColoring f)
    {e : Finset V} {e' : Finset W} (he : e ∈ X.edges) (he' : e' ∈ Y.edges) :
    GridLegalColoring (fun p : e × e' => f (p.1.val,p.2.val)) := by
  intro σ
  rcases hf _ (matching_edge_prod he he' σ) with hm | hr
  · left
    intro a b
    exact hm _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  · right
    intro a b hab
    exact Subtype.ext (congrArg Prod.fst (hr
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hab))

theorem LegalColoring.grid_constant_of_collision (hr : 4 ≤ r)
    {f : V × W → C} (hf : (X.prod Y).LegalColoring f)
    {e : Finset V} {e' : Finset W} (he : e ∈ X.edges) (he' : e' ∈ Y.edges)
    {u u' : V} {v v' : W} (hu : u ∈ e) (hu' : u' ∈ e) (hv : v ∈ e') (hv' : v' ∈ e')
    (huu' : u ≠ u') (hvv' : v ≠ v') (hcolor : f (u,v) = f (u',v')) :
    ∀ x ∈ e, ∀ y ∈ e', f (x,y) = f (u,v) := by
  have hcard : Fintype.card e = Fintype.card e' := by
    rw [Fintype.card_coe,Fintype.card_coe,X.uniform e he,Y.uniform e' he']
  have hfour : 4 ≤ Fintype.card e := by rw [Fintype.card_coe,X.uniform e he]; exact hr
  have h := (hf.grid he he').constant_of_cross_collision hcard hfour
    (show (⟨u,hu⟩ : e) ≠ ⟨u',hu'⟩ from fun h => huu' (congrArg Subtype.val h))
    (show (⟨v,hv⟩ : e') ≠ ⟨v',hv'⟩ from fun h => hvv' (congrArg Subtype.val h)) hcolor
  intro x hx y hy
  exact h ⟨x,hx⟩ ⟨y,hy⟩

theorem legal_prod_surjective_column_step (hr : 4 ≤ r)
    {f : V × W → C} (hf : (X.prod Y).LegalColoring f) (hX : X.TwoCovered)
    {y y' : W} (hyy' : Y.ShadowAdj y y')
    (hsurj : Function.Surjective (fun x => f (x,y))) :
    ∀ x, f (x,y') = f (x,y) := by
  intro x
  obtain ⟨u,hu⟩ := hsurj (f (x,y'))
  by_cases hux : u = x
  · subst u
    exact hu.symm
  obtain ⟨e,he,hue,hxe⟩ := hX hux
  obtain ⟨hne,e',he',hye',hy'e'⟩ := hyy'
  have hgrid := hf.grid_constant_of_collision hr he he' hue hxe hye' hy'e' hux hne hu
  exact hu.symm.trans (hgrid x hxe y hye').symm

/-- Lemma 7.4, in arbitrary color type: a legal coloring of `X × Y` whose
one column is surjective depends only on the `X` coordinate. -/
theorem legal_prod_depends_on_first_coordinate_of_surjective_column (hr : 4 ≤ r)
    {f : V × W → C} (hf : (X.prod Y).LegalColoring f)
    (hX : X.TwoCovered) (hY : Y.ShadowConnected) (y₀ : W)
    (hsurj : Function.Surjective (fun x => f (x,y₀))) :
    ∀ x y, f (x,y) = f (x,y₀) := by
  have hpath (y : W) : ∀ x, f (x,y) = f (x,y₀) := by
    have h := hY y₀ y
    induction h with
    | refl => exact fun _ => rfl
    | @tail y z _ hyz ih =>
      have hsurj' : Function.Surjective (fun x => f (x,y)) := by
        intro c
        obtain ⟨x,hx⟩ := hsurj c
        exact ⟨x,(ih x).trans hx⟩
      exact fun x => (legal_prod_surjective_column_step hr hf hX hyz hsurj' x).trans (ih x)
  exact fun x y => hpath y x

end SingleSpectrum.RGraph
