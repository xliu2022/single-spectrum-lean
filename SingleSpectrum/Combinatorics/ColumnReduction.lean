/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.GeneralColoringExtension

/-!
# Recoloring a product whose columns miss a color

This is the combinatorial construction in Claim 7.6.  Its hypothesis says
that a nonconstant column is not legal on the first factor; Lemma 7.3 supplies
that fact when every column misses a color.  Every monochromatic edge of the
new coloring consists entirely of columns which were already constant.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V W C : Type*} [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]
  {X : RGraph r V} {Y : RGraph r W}

def ColumnConstant (f : V × W → C) (y : W) : Prop :=
  ∀ u v, f (u,y) = f (v,y)

def BadColumnColor (X : RGraph r V) (f : V × W → C) (y : W) (c : C) : Prop :=
  ∃ e ∈ X.edges,
    (¬ ∀ u ∈ e, ∀ v ∈ e, f (u,y) = f (v,y)) ∧
      ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ f (u,y) = c ∧ f (v,y) = c

omit [Fintype W] [DecidableEq W] in
theorem exists_badColumnColor_of_not_legal {f : V × W → C} {y : W}
    (h : ¬ X.LegalColoring (fun x => f (x,y))) : ∃ c, BadColumnColor X f y c := by
  classical
  by_contra hbad
  apply h
  intro e he
  by_cases hm : ∀ u ∈ e, ∀ v ∈ e, f (u,y) = f (v,y)
  · exact Or.inl hm
  · right
    intro u hu v hv huv
    by_contra hne
    exact hbad ⟨f (u,y),e,he,hm,u,hu,v,hv,hne,rfl,huv.symm⟩

/-- A repeated color on a non-monochromatic column edge is absent from every
neighboring column. -/
theorem BadColumnColor.absent_from_neighbor (hr : 4 ≤ r)
    {f : V × W → C} (hf : (X.prod Y).LegalColoring f) (hX : X.TwoCovered)
    {y y' : W} {c : C} (hbad : BadColumnColor X f y c) (hyy' : Y.ShadowAdj y y') :
    ∀ x, f (x,y') ≠ c := by
  intro x hx
  obtain ⟨e,he,hnot,u,hu,v,hv,huv,huc,hvc⟩ := hbad
  have hchoose : ∃ s ∈ e, ∃ t ∈ e, s ≠ t ∧ s ≠ x ∧ f (s,y) = c ∧ f (t,y) = c := by
    by_cases hux : u = x
    · subst x
      exact ⟨v,hv,u,hu,huv.symm,huv.symm,hvc,huc⟩
    · exact ⟨u,hu,v,hv,huv,hux,huc,hvc⟩
  obtain ⟨s,hs,t,ht,hst,hsx,hsc,htc⟩ := hchoose
  obtain ⟨e₀,he₀,hse₀,hxe₀⟩ := hX hsx
  obtain ⟨hyne,e',he',hye',hy'e'⟩ := hyy'
  have hgrid₀ := hf.grid_constant_of_collision hr he₀ he' hse₀ hxe₀ hye' hy'e'
    hsx hyne (hsc.trans hx.symm)
  have hsy' : f (s,y') = c := (hgrid₀ s hse₀ y' hy'e').trans hsc
  have hgrid := hf.grid_constant_of_collision hr he he' ht hs hye' hy'e'
    hst.symm hyne (htc.trans hsy'.symm)
  apply hnot
  intro a ha b hb
  exact (hgrid a ha y hye').trans (hgrid b hb y hye').symm

/-- The data needed to transfer the structured color classes from a product
to its second factor. -/
structure ColumnReduction (Y : RGraph r W) (f : V × W → C) (g : W → C) : Prop where
  legal : Y.LegalColoring g
  appears : ∀ y, ∃ x, f (x,y) = g y
  agrees : ∀ y, ColumnConstant f y → ∀ x, f (x,y) = g y
  monochromatic_edges : ∀ e ∈ Y.edges,
    (∀ u ∈ e, ∀ v ∈ e, g u = g v) → ∀ y ∈ e, ∀ x, f (x,y) = g y

/-- The pure coloring part of Claim 7.6.  It makes no assertion about an
unproved color-count lemma: nonconstant columns are explicitly assumed to
be illegal, and the conclusion is an actual legal coloring of `Y`. -/
theorem exists_legal_column_reduction [Nonempty V] (hr : 4 ≤ r)
    {f : V × W → C} (hf : (X.prod Y).LegalColoring f)
    (hX : X.TwoCovered) (hno : X.NoIsolatedVertices)
    (hcolumns : ∀ y, ¬ ColumnConstant f y → ¬ X.LegalColoring (fun x => f (x,y))) :
    ∃ g : W → C, ColumnReduction Y f g := by
  classical
  let x₀ : V := Classical.choice inferInstance
  have hchoose (y : W) : ∃ c : C,
      (ColumnConstant f y → ∀ x, f (x,y) = c) ∧
      (¬ ColumnConstant f y → BadColumnColor X f y c) := by
    by_cases hy : ColumnConstant f y
    · exact ⟨f (x₀,y),fun _ x => hy x x₀,fun h => (h hy).elim⟩
    · obtain ⟨c,hc⟩ := exists_badColumnColor_of_not_legal (hcolumns y hy)
      exact ⟨c,fun h => (hy h).elim,fun _ => hc⟩
  choose g hconstant hbad using hchoose
  have happears (y : W) : ∃ x, f (x,y) = g y := by
    by_cases hy : ColumnConstant f y
    · exact ⟨x₀,hconstant y hy x₀⟩
    · obtain ⟨e,he,hn,u,hu,v,hv,hne,huc,hvc⟩ := hbad y hy
      exact ⟨u,huc⟩
  have hrepeat {e : Finset W} (he : e ∈ Y.edges) {y z : W}
      (hy : y ∈ e) (hz : z ∈ e) (hyz : y ≠ z) (hc : g y = g z) :
      (∀ w ∈ e, g w = g y) ∧ ∀ w ∈ e, ∀ x, f (x,w) = g y := by
    have hyconstant : ColumnConstant f y := by
      by_contra hn
      obtain ⟨x,hx⟩ := happears z
      exact (hbad y hn).absent_from_neighbor hr hf hX ⟨hyz,e,he,hy,hz⟩ x (hx.trans hc.symm)
    have hzconstant : ColumnConstant f z := by
      by_contra hn
      obtain ⟨x,hx⟩ := happears y
      exact (hbad z hn).absent_from_neighbor hr hf hX ⟨hyz.symm,e,he,hz,hy⟩ x (hx.trans hc)
    have hwhole (w : W) (hw : w ∈ e) (x : V) : f (x,w) = g y := by
      obtain ⟨a,ha,hxa⟩ := hno x
      obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < a.card by rw [X.uniform a ha]; omega)
      obtain ⟨t,ht,hts⟩ := Finset.exists_mem_ne
        (show 1 < a.card by rw [X.uniform a ha]; omega) s
      have hscolor := hconstant y hyconstant s
      have htcolor := hconstant z hzconstant t
      have hgrid := hf.grid_constant_of_collision hr ha he hs ht hy hz hts.symm hyz
        (hscolor.trans (hc.trans htcolor.symm))
      exact (hgrid x hxa w hw).trans hscolor
    refine ⟨?_,hwhole⟩
    intro w hw
    obtain ⟨x,hx⟩ := happears w
    exact hx.symm.trans (hwhole w hw x)
  refine ⟨g,?_,happears,hconstant,?_⟩
  · intro e he
    by_cases hinj : Set.InjOn g (e : Set W)
    · exact Or.inr hinj
    · have hex : ∃ y ∈ e, ∃ z ∈ e, y ≠ z ∧ g y = g z := by
        by_contra h
        apply hinj
        intro y hy z hz hyz
        by_contra hne
        exact h ⟨y,hy,z,hz,hne,hyz⟩
      obtain ⟨y,hy,z,hz,hne,hc⟩ := hex
      have hwhole := (hrepeat he hy hz hne hc).1
      exact Or.inl (fun a ha b hb => (hwhole a ha).trans (hwhole b hb).symm)
  · intro e he hmono w hw x
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < e.card by rw [Y.uniform e he]; omega)
    obtain ⟨z,hz,hzy⟩ := Finset.exists_mem_ne (show 1 < e.card by rw [Y.uniform e he]; omega) y
    obtain ⟨hcol,hwhole⟩ := hrepeat he hy hz hzy.symm (hmono y hy z hz)
    exact (hwhole w hw x).trans (hcol w hw).symm

end SingleSpectrum.RGraph
