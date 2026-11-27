/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.EdgeMatching
public import SingleSpectrum.Combinatorics.Rectangle
public import SingleSpectrum.Lagrangian.StarBound

/-! # Anchor columns in homomorphisms to suspensions

Rectangular rigidity is applied on one edge of the second factor at a time.
This proves anchor constancy at every nonisolated second-factor vertex without
requiring connected components or deleting isolated vertices first.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [Fintype A] [Fintype B]

def anchorIndicator {k : ℕ} (h : A × B → C ⊕ Fin k) (j : Fin k) (u : A) (v : B) : ℕ :=
  if h (u, v) = Sum.inr j then 1 else 0

private theorem two_terms_nat_sum_eq {I : Type*} [Fintype I] [DecidableEq I]
    {a b : I} (hab : a ≠ b) (f g : I → ℕ)
    (hs : ∑ i, f i = ∑ i, g i) (ho : ∀ i, i ≠ a → i ≠ b → f i = g i) :
    f a + f b = g a + g b := by
  have ha : a ∈ (Finset.univ : Finset I) := Finset.mem_univ a
  have hb : b ∈ (Finset.univ : Finset I).erase a := by simp [hab.symm]
  have hf0 := Finset.sum_erase_add (Finset.univ : Finset I) f ha
  have hg0 := Finset.sum_erase_add (Finset.univ : Finset I) g ha
  have hf1 := Finset.sum_erase_add ((Finset.univ : Finset I).erase a) f hb
  have hg1 := Finset.sum_erase_add ((Finset.univ : Finset I).erase a) g hb
  have hrest : ∑ i ∈ ((Finset.univ : Finset I).erase a).erase b, f i =
      ∑ i ∈ ((Finset.univ : Finset I).erase a).erase b, g i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ho i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  omega

theorem sum_anchorIndicator_matching {k : ℕ} {X : RGraph (k + 3) A}
    {Y : RGraph (k + 3) B} {T : RGraph 3 C}
    (h : Hom (X.prod Y) (T.suspension k)) (j : Fin k)
    {e : Finset A} {f : Finset B} (he : e ∈ X.edges) (hf : f ∈ Y.edges) (σ : e ≃ f) :
    (∑ u : e, anchorIndicator h j u.val (σ u).val) = 1 := by
  let E := Finset.univ.image (fun u : e => (u.val, (σ u).val))
  have hE : E ∈ (X.prod Y).edges := matching_edge_prod he hf σ
  have hmem : Sum.inr j ∈ E.image h := by
    obtain ⟨a, ha, hea⟩ := mem_suspension.mp (h.map_mem hE)
    rw [← hea]
    exact inr_mem_suspensionEdge k a j
  have hsum : (∑ p ∈ E, anchorIndicator h j p.1 p.2) = 1 := by
    calc
      _ = ∑ z ∈ E.image h, if z = Sum.inr j then (1 : ℕ) else 0 := by
        rw [Finset.sum_image (h.injOn_edge hE)]
        rfl
      _ = 1 := by simp [hmem]
  have hinj : Function.Injective (fun u : e => (u.val, (σ u).val)) := by
    intro u v huv
    exact Subtype.ext (congrArg Prod.fst huv)
  change (∑ p ∈ Finset.univ.image (fun u : e => (u.val, (σ u).val)),
    anchorIndicator h j p.1 p.2) = 1 at hsum
  rwa [Finset.sum_image hinj.injOn] at hsum

theorem anchorIndicator_rectangle_on_edges {k : ℕ} {X : RGraph (k + 3) A}
    {Y : RGraph (k + 3) B} {T : RGraph 3 C}
    (h : Hom (X.prod Y) (T.suspension k)) (j : Fin k)
    {e : Finset A} {f : Finset B} (he : e ∈ X.edges) (hf : f ∈ Y.edges)
    {u u' : A} {v v' : B} (hu : u ∈ e) (hu' : u' ∈ e)
    (hv : v ∈ f) (hv' : v' ∈ f) (huu' : u ≠ u') (hvv' : v ≠ v') :
    anchorIndicator h j u v + anchorIndicator h j u' v' =
      anchorIndicator h j u v' + anchorIndicator h j u' v := by
  let a : e := ⟨u, hu⟩
  let a' : e := ⟨u', hu'⟩
  let b : f := ⟨v, hv⟩
  let b' : f := ⟨v', hv'⟩
  have haa' : a ≠ a' := fun h => huu' (congrArg Subtype.val h)
  have hbb' : b ≠ b' := fun h => hvv' (congrArg Subtype.val h)
  have hcard : Fintype.card e = Fintype.card f := by
    rw [Fintype.card_coe, Fintype.card_coe, X.uniform e he, Y.uniform f hf]
  obtain ⟨σ, hσa, hσa'⟩ := grid_exists_equiv_two_points hcard haa' hbb'
  let τ := (Equiv.swap a a').trans σ
  have hsum : (∑ w : e, anchorIndicator h j w.val (σ w).val) =
      ∑ w : e, anchorIndicator h j w.val (τ w).val :=
    (sum_anchorIndicator_matching h j he hf σ).trans (sum_anchorIndicator_matching h j he hf τ).symm
  have hother (w : e) (hwa : w ≠ a) (hwa' : w ≠ a') :
      anchorIndicator h j w.val (σ w).val = anchorIndicator h j w.val (τ w).val := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hwa hwa']
  have hh := two_terms_nat_sum_eq haa'
    (fun w : e => anchorIndicator h j w.val (σ w).val)
    (fun w : e => anchorIndicator h j w.val (τ w).val) hsum hother
  simpa [τ, hσa, hσa', a, a', b, b'] using hh

theorem anchorIndicator_rectangle_on_second_edge {k : ℕ} {X : RGraph (k + 3) A}
    {Y : RGraph (k + 3) B} {T : RGraph 3 C}
    (hX : X.TwoCovered) (h : Hom (X.prod Y) (T.suspension k)) (j : Fin k)
    {f : Finset B} (hf : f ∈ Y.edges) (u u' : A) (v v' : f) :
    anchorIndicator h j u v.val + anchorIndicator h j u' v'.val =
      anchorIndicator h j u v'.val + anchorIndicator h j u' v.val := by
  by_cases huu' : u = u'
  · subst u'
    omega
  by_cases hvv' : v = v'
  · subst v'
    omega
  obtain ⟨e, he, hu, hu'⟩ := hX huu'
  exact anchorIndicator_rectangle_on_edges h j he hf hu hu' v.property v'.property huu'
    (fun hh => hvv' (Subtype.ext hh))

omit [Fintype A] in
/-- A natural weighting summing to one on every edge of a two-covered graph
is supported at a single vertex, which therefore lies in every edge. -/
theorem TwoCovered.common_vertex_of_edge_sum_one {r : ℕ} {X : RGraph r A}
    (hX : X.TwoCovered) (hE : X.edges.Nonempty) (g : A → ℕ)
    (hg : ∀ e ∈ X.edges, (∑ u ∈ e, g u) = 1) :
    ∃ u : A, ∀ e ∈ X.edges, u ∈ e := by
  obtain ⟨e, he⟩ := hE
  have hex : ∃ u ∈ e, 0 < g u := by
    by_contra h
    push Not at h
    have hz : ∑ u ∈ e, g u = 0 := Finset.sum_eq_zero (fun u hu => Nat.eq_zero_of_le_zero (h u hu))
    have hone := hg e he
    omega
  obtain ⟨u, hu, hgu⟩ := hex
  have hzero (v : A) (hvu : v ≠ u) : g v = 0 := by
    by_contra hv
    obtain ⟨f, hf, huf, hvf⟩ := hX hvu.symm
    have hsub : ({u, v} : Finset A) ⊆ f := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨huf, hvf⟩
    have hle : g u + g v ≤ ∑ w ∈ f, g w := by
      simpa [Finset.sum_pair hvu.symm] using (Finset.sum_le_sum_of_subset (f := g) hsub)
    have hone := hg f hf
    omega
  refine ⟨u, ?_⟩
  intro f hf
  by_contra huf
  have hz : ∑ v ∈ f, g v = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    exact hzero v (fun h => huf (h ▸ hv))
  have hone := hg f hf
  omega

/-- Anchor indicators cannot depend nontrivially on the first coordinate
above the star threshold. -/
theorem anchorIndicator_column_eq {k : ℕ} {X : RGraph (k + 3) A}
    {Y : RGraph (k + 3) B} {T : RGraph 3 C}
    (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (j : Fin k)
    {v : B} (hv : ∃ f ∈ Y.edges, v ∈ f) (u u' : A) :
    anchorIndicator h j u v = anchorIndicator h j u' v := by
  obtain ⟨f, hf, hvf⟩ := hv
  let : Nonempty A := ⟨u⟩
  let : Nonempty f := ⟨⟨v, hvf⟩⟩
  have h01 (a : A) (b : f) : anchorIndicator h j a b.val ≤ 1 := by
    unfold anchorIndicator
    split_ifs <;> omega
  rcases zero_one_rectangle (fun a : A => fun b : f => anchorIndicator h j a b.val) h01
    (anchorIndicator_rectangle_on_second_edge hX h j hf) with ⟨g, hg⟩ | ⟨g, hg⟩
  · have hs (e : Finset A) (he : e ∈ X.edges) : (∑ a ∈ e, g a) = 1 := by
      let σ : e ≃ f := e.equivOfCardEq (by rw [X.uniform e he, Y.uniform f hf])
      calc
        _ = ∑ a : e, g a.val := (Finset.sum_coe_sort e g).symm
        _ = ∑ a : e, anchorIndicator h j a.val (σ a).val := by
          apply Finset.sum_congr rfl
          intro a _
          exact (hg a.val (σ a)).symm
        _ = 1 := sum_anchorIndicator_matching h j he hf σ
    obtain ⟨a, ha⟩ := hX.common_vertex_of_edge_sum_one
      (X.edges_nonempty_of_lagrangian_pos (by linarith)) g hs
    have hstar := lagrangian_lt_half_of_common_vertex (n := k + 2) (by omega) X a ha
    linarith
  · exact (hg u ⟨v, hvf⟩).trans (hg u' ⟨v, hvf⟩).symm

theorem suspension_anchor_column_constant {k : ℕ} {X : RGraph (k + 3) A}
    {Y : RGraph (k + 3) B} {T : RGraph 3 C}
    (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (j : Fin k)
    {v : B} (hv : ∃ f ∈ Y.edges, v ∈ f) {u : A}
    (hu : h (u, v) = Sum.inr j) (u' : A) : h (u', v) = Sum.inr j := by
  have heq := anchorIndicator_column_eq hX hlag h j hv u u'
  simpa [anchorIndicator, hu] using heq.symm

end SingleSpectrum.RGraph
