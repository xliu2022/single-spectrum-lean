/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Sparsity
public import SingleSpectrum.Hypergraph.LegalColoring
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Finite counting lemmas for majority recovery

These are the codegree and incidence arguments in Lemma 3.4.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

theorem recovery_triple_right_injective {Q : RGraph 3 V} {a b c d : V}
    (hc : {a, b, c} ∈ Q.edges) (_hd : {a, b, d} ∈ Q.edges)
    (h : ({a, b, c} : Finset V) = {a, b, d}) : c = d := by
  have hmem : c ∈ ({a, b, d} : Finset V) := h ▸ (by simp : c ∈ ({a, b, c} : Finset V))
  have hdist := triple_edge_distinct hc
  simpa [hdist.2.1.symm, hdist.2.2.symm] using hmem

/-- Three neighbors of a pair must repeat when codegree is at most two. -/
theorem CodegreeLe.recovery_three_neighbors {Q : RGraph 3 V} (hQ : Q.CodegreeLe 2)
    {a b c d e : V} (hc : {a, b, c} ∈ Q.edges) (hd : {a, b, d} ∈ Q.edges)
    (he : {a, b, e} ∈ Q.edges) : c = d ∨ c = e ∨ d = e := by
  by_contra h
  push Not at h
  have hcd : ({a, b, c} : Finset V) ≠ {a, b, d} := fun hh =>
    h.1 (recovery_triple_right_injective hc hd hh)
  have hce : ({a, b, c} : Finset V) ≠ {a, b, e} := fun hh =>
    h.2.1 (recovery_triple_right_injective hc he hh)
  have hde : ({a, b, d} : Finset V) ≠ {a, b, e} := fun hh =>
    h.2.2 (recovery_triple_right_injective hd he hh)
  have hsub : ({ {a, b, c}, {a, b, d}, {a, b, e} } : Finset (Finset V)) ⊆
      Q.edges.filter (fun s => a ∈ s ∧ b ∈ s) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp_all
  have hlo := Finset.card_le_card hsub
  have hhi := hQ (triple_edge_distinct hc).1
  simp only [codegree] at hhi
  simp [hcd, hce, hde] at hlo
  omega

/-- Four edges arranged in two pairs around a new head value force at least
three distinct edges through that value. -/
theorem recovery_new_head_degree {Q : RGraph 3 V} (hQ : Q.CodegreeLe 2)
    {E : Finset (Finset V)} (hE : E ⊆ Q.edges)
    {a b c u v u' v' : V}
    (h1 : {a, b, u} ∈ E) (h2 : {a, b, u'} ∈ E)
    (h3 : {a, c, v} ∈ E) (h4 : {a, c, v'} ∈ E)
    (huu : u ≠ u') (hvv : v ≠ v') (huv : u ≠ v) (huv' : u ≠ v') :
    3 ≤ (E.filter (fun e => a ∈ e)).card := by
  have hbc : b ≠ c := by
    intro h
    subst c
    rcases hQ.recovery_three_neighbors (hE h1) (hE h3) (hE h4) with h | h | h
    · exact huv h
    · exact huv' h
    · exact hvv h
  let P : Finset (Finset V) := {{a, b, u}, {a, b, u'}}
  let R : Finset (Finset V) := {{a, c, v}, {a, c, v'}}
  have hp : P.card = 2 := by
    have hh : ({a, b, u} : Finset V) ≠ {a, b, u'} := fun h =>
      huu (recovery_triple_right_injective (hE h1) (hE h2) h)
    simp [P, hh]
  have hr : R.card = 2 := by
    have hh : ({a, c, v} : Finset V) ≠ {a, c, v'} := fun h =>
      hvv (recovery_triple_right_injective (hE h3) (hE h4) h)
    simp [R, hh]
  have hsub : P ∪ R ⊆ E.filter (fun e => a ∈ e) := by
    intro e he
    simp only [P, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (rfl | rfl) | (rfl | rfl) <;> simp_all
  have hi : P ∩ R ⊆ {{a, b, c}} := by
    intro e he
    obtain ⟨hep, her⟩ := Finset.mem_inter.mp he
    have hea : a ∈ e := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl <;> simp
    have heb : b ∈ e := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl <;> simp
    have hec : c ∈ e := by
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at her
      rcases her with rfl | rfl <;> simp
    have heQ : e ∈ Q.edges := by
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl
      · exact hE h1
      · exact hE h2
    have hab : a ≠ b := (triple_edge_distinct (hE h1)).1
    have hac : a ≠ c := (triple_edge_distinct (hE h3)).1
    apply Finset.mem_singleton.mpr
    symm
    apply Finset.eq_of_subset_of_card_le
    · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hea (And.intro heb hec)
    · rw [Q.uniform e heQ]
      simp [hab, hac, hbc]
  have hiCard := Finset.card_le_card hi
  have huCard := Finset.card_le_card hsub
  have hid := Finset.card_union_add_card_inter P R
  simp only [Finset.card_singleton, hp, hr] at hiCard hid
  omega

/-- The incidence obstruction for a nonempty set of new head values.
Every new value has degree at least three, every edge has at most two new
values, and a fixed pair has codegree at most two. -/
theorem recovery_incidence_obstruction {Q : RGraph 3 V} (hQ : Q.CodegreeLe 2)
    {A : Finset V} {E : Finset (Finset V)} (hA : A.Nonempty) (hE : E ⊆ Q.edges)
    (hdegree : ∀ a ∈ A, 3 ≤ (E.filter (fun e => a ∈ e)).card)
    (hedge : ∀ e ∈ E, (A.filter (fun a => a ∈ e)).card ≤ 2)
    (hsmall : E.card ≤ A.card + 1) : False := by
  have hcount : A.card * 3 ≤ E.card * 2 := by
    exact Finset.card_mul_le_card_mul (r := fun a e => a ∈ e) hdegree hedge
  have hAc : A.card ≤ 2 := by omega
  have hAp : 0 < A.card := Finset.card_pos.mpr hA
  by_cases hA1 : A.card = 1
  · obtain ⟨a, ha⟩ := hA
    have hd := hdegree a ha
    have hf := Finset.card_filter_le (s := E) (p := fun e => a ∈ e)
    omega
  · have hA2 : A.card = 2 := by omega
    obtain ⟨a, b, hab, hAB⟩ := Finset.card_eq_two.mp hA2
    have ha : a ∈ A := by simp [hAB]
    have hb : b ∈ A := by simp [hAB]
    have hda := hdegree a ha
    have hdb := hdegree b hb
    let Ea := E.filter (fun e => a ∈ e)
    let Eb := E.filter (fun e => b ∈ e)
    have hint : Ea ∩ Eb ⊆ Q.edges.filter (fun e => a ∈ e ∧ b ∈ e) := by
      intro e he
      obtain ⟨hea, heb⟩ := Finset.mem_inter.mp he
      exact Finset.mem_filter.mpr ⟨hE (Finset.mem_filter.mp hea).1,
        (Finset.mem_filter.mp hea).2, (Finset.mem_filter.mp heb).2⟩
    have hi : (Ea ∩ Eb).card ≤ 2 :=
      (Finset.card_le_card hint).trans (hQ hab)
    have hu : (Ea ∪ Eb).card ≤ E.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hid := Finset.card_union_add_card_inter Ea Eb
    change 3 ≤ Ea.card at hda
    change 3 ≤ Eb.card at hdb
    omega

end SingleSpectrum.RGraph
