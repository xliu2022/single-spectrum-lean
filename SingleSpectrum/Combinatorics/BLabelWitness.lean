/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.BNeighborhoods
public import Mathlib.Data.Finset.Sum

/-! # Labeled witnesses for the weighted four-edge `B` proof

Labels may have the same vertex image. This is the homomorphism version of
the families `F_t`, and removes all finite-size collision errors. We record
only the property that every `t+2` labels have an edge in their image.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

structure BLabelWitness (H : RGraph 3 V) (A C : Finset V) (t : ℕ) where
  Label : Type
  [fintypeLabel : Fintype Label]
  [decidableLabel : DecidableEq Label]
  left : Finset Label
  right : Finset Label
  disjoint : Disjoint left right
  partition : left ∪ right = Finset.univ
  left_card : left.card = t + 1
  right_card : right.card = t
  map : Label → V
  left_mem : ∀ i ∈ left, map i ∈ A
  right_mem : ∀ i ∈ right, map i ∈ C
  large_image : ∀ S : Finset Label, t + 2 ≤ S.card →
    ∃ e ∈ H.edges, e ⊆ S.image map

attribute [instance] BLabelWitness.fintypeLabel BLabelWitness.decidableLabel

theorem BLabelWitness.card_label {H : RGraph 3 V} {A C : Finset V} {t : ℕ}
    (w : BLabelWitness H A C t) : Fintype.card w.Label = 2 * t + 1 := by
  rw [← Finset.card_univ, ← w.partition, Finset.card_union_of_disjoint w.disjoint,
    w.left_card, w.right_card]
  omega

/-- A triangle in a link gives the initial five-label witness; its two
right labels are allowed to have the same image. -/
def bLabelWitness_of_triangle {H : RGraph 3 V} {A C : Finset V}
    (a : Fin 3 → V) (c : V) (ha : ∀ i, a i ∈ A) (hc : c ∈ C)
    (hedge : ∀ i j, i ≠ j → H.tripleAdjacent c (a i) (a j)) :
    BLabelWitness H A C 2 where
  Label := Fin 3 ⊕ Fin 2
  left := Finset.univ.disjSum ∅
  right := (∅ : Finset (Fin 3)).disjSum Finset.univ
  disjoint := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    cases i <;> simp_all
  partition := by ext i; cases i <;> simp
  left_card := by simp
  right_card := by simp
  map := Sum.elim a (fun _ => c)
  left_mem := by intro i hi; cases i <;> simp_all
  right_mem := by intro i hi; cases i <;> simp_all
  large_image := by
    intro S hS
    have hsum := S.card_toLeft_add_card_toRight
    have hl : S.toLeft.card ≤ 3 := by simpa using Finset.card_le_univ S.toLeft
    have hr : S.toRight.card ≤ 2 := by simpa using Finset.card_le_univ S.toRight
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < S.toLeft.card by omega)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < S.toRight.card by omega)
    refine ⟨{c, a i, a j}, hedge i j hij, ?_⟩
    have hc' : c ∈ S.image (Sum.elim a (fun _ : Fin 2 => c)) :=
      Finset.mem_image.mpr ⟨Sum.inr z, Finset.mem_toRight.mp hz, rfl⟩
    have hi' : a i ∈ S.image (Sum.elim a (fun _ : Fin 2 => c)) :=
      Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_toLeft.mp hi, rfl⟩
    have hj' : a j ∈ S.image (Sum.elim a (fun _ : Fin 2 => c)) :=
      Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_toLeft.mp hj, rfl⟩
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨hc', hi', hj'⟩

/-- Add one left and one right label when their images share at least
`t+1` old neighboring labels. -/
theorem BLabelWitness.extend {H : RGraph 3 V} {A C : Finset V} {t : ℕ}
    (w : BLabelWitness H A C t) {u v : V} (hu : u ∈ A) (hv : v ∈ C)
    (hlarge : t + 1 ≤
      (Finset.univ.filter (fun i : w.Label => H.tripleAdjacent u v (w.map i))).card) :
    Nonempty (BLabelWitness H A C (t + 1)) := by
  classical
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hlarge
  let f : w.Label ⊕ Fin 2 → V := Sum.elim w.map (fun j => if j = 0 then u else v)
  refine ⟨{
    Label := w.Label ⊕ Fin 2
    left := w.left.disjSum {0}
    right := w.right.disjSum {1}
    disjoint := ?_
    partition := ?_
    left_card := ?_
    right_card := ?_
    map := f
    left_mem := ?_
    right_mem := ?_
    large_image := ?_
  }⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    cases i with
    | inl i => exact Finset.disjoint_left.mp w.disjoint (by simpa using hi) (by simpa using hj)
    | inr i => simp_all
  · ext i
    cases i with
    | inl i =>
      have hi : i ∈ w.left ∪ w.right := w.partition.symm ▸ Finset.mem_univ i
      simpa using hi
    | inr i => fin_cases i <;> simp
  · simp [w.left_card]
  · simp [w.right_card]
  · intro i hi
    cases i with
    | inl i => exact w.left_mem i (by simpa using hi)
    | inr i =>
      have hi' : i = 0 := by simpa using hi
      simpa [f, hi'] using hu
  · intro i hi
    cases i with
    | inl i => exact w.right_mem i (by simpa using hi)
    | inr i =>
      have hi' : i = 1 := by simpa using hi
      simpa [f, hi'] using hv
  · intro S hS
    by_cases hOld : t + 2 ≤ S.toLeft.card
    · obtain ⟨e, he, hes⟩ := w.large_image S.toLeft hOld
      refine ⟨e, he, ?_⟩
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hes ha)
      exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_toLeft.mp hi, rfl⟩
    · have hsum := S.card_toLeft_add_card_toRight
      have hright : S.toRight.card ≤ 2 := by simpa using Finset.card_le_univ S.toRight
      have hleft : S.toLeft.card = t + 1 := by omega
      have hrightEq : S.toRight = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
      have hinter : (Q ∩ S.toLeft).Nonempty := by
        by_contra hn
        have hd : Disjoint Q S.toLeft :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
        have hcard := Finset.card_le_univ (Q ∪ S.toLeft)
        rw [Finset.card_union_of_disjoint hd, hQc, hleft, w.card_label] at hcard
        omega
      obtain ⟨i, hi⟩ := hinter
      obtain ⟨hiQ, hiS⟩ := Finset.mem_inter.mp hi
      have he : H.tripleAdjacent u v (w.map i) := (Finset.mem_filter.mp (hQ hiQ)).2
      refine ⟨{u, v, w.map i}, he, ?_⟩
      have hu' : u ∈ S.image f := by
        refine Finset.mem_image.mpr ⟨Sum.inr 0, Finset.mem_toRight.mp ?_, ?_⟩
        · rw [hrightEq]; exact Finset.mem_univ _
        · simp [f]
      have hv' : v ∈ S.image f := by
        refine Finset.mem_image.mpr ⟨Sum.inr 1, Finset.mem_toRight.mp ?_, ?_⟩
        · rw [hrightEq]; exact Finset.mem_univ _
        · simp [f]
      have hi' : w.map i ∈ S.image f :=
        Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_toLeft.mp hiS, rfl⟩
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨hu', hv', hi'⟩

end SingleSpectrum.RGraph
