/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.BLinkBounds
public import SingleSpectrum.Analysis.BWeightBounds

/-! # The two independent neighborhoods in the weighted `B` proof -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

structure BPartitionData (H : RGraph 3 V) (x : V → ℝ) (δ : ℝ) where
  first : Finset V
  middle : Finset V
  last : Finset V
  middle_last_disjoint : Disjoint middle last
  middle_last_union : middle ∪ last = firstᶜ
  first_independent : H.IndependentOn first
  last_independent : H.IndependentOn last
  pair_max : ∀ a b, H.pairNeighborhoodMass x a b ≤ ∑ v ∈ first, x v
  parameters : BWeightParameters δ (∑ v ∈ first, x v)
    (∑ v ∈ middle, x v) (∑ v ∈ last, x v)

theorem exists_bPartitionData {H : RGraph 3 V}
    (hB : ¬ Nonempty (Hom fourEdgeB H)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {δ : ℝ} (hdensity : 4 / 9 < δ)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ) :
    Nonempty (BPartitionData H x δ) := by
  classical
  obtain ⟨v₀, hv₀⟩ := weightSupport_nonempty hx
  let : Nonempty V := ⟨v₀⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => H.pairNeighborhoodMass x p.1 p.2) Finset.univ_nonempty
  let A := H.pairNeighborhood p.1 p.2
  have hA : H.IndependentOn A := pairNeighborhood_independent hB p.1 p.2
  have hmax (a b : V) : H.pairNeighborhoodMass x a b ≤ ∑ v ∈ A, x v := by
    calc
      _ ≤ H.pairNeighborhoodMass x p.1 p.2 := hp (a, b) (Finset.mem_univ _)
      _ = _ := H.pairNeighborhoodMass_eq_sum x p.1 p.2
  have hδle : δ ≤ ∑ v ∈ A, x v := by
    have hh := H.linkBetween_rowSum_le hx.1 hmax v₀ Finset.univ
    simpa only [hstationary v₀, hx.2, mul_one] using hh
  have hαpos : 0 < ∑ v ∈ A, x v := by linarith
  have hAne : A.Nonempty := by
    by_contra hn
    have hh := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [hh] at hαpos
  obtain ⟨v, hv⟩ := hAne
  obtain ⟨a, ha, hbest⟩ := Finset.exists_max_image A (H.pairNeighborhoodMass x v) ⟨v, hv⟩
  let C := H.pairNeighborhood v a
  let B := Aᶜ \ C
  have hC : H.IndependentOn C := pairNeighborhood_independent hB v a
  have hCA : C ⊆ Aᶜ := by
    intro z hz
    apply Finset.mem_compl.mpr
    intro hzA
    exact hA.no_triple hv ha hzA ((mem_pairNeighborhood H v a z).mp hz)
  have hBC : Disjoint B C := Finset.sdiff_disjoint
  have hcover : B ∪ C = Aᶜ := Finset.sdiff_union_of_subset hCA
  have hcrossUpper : H.linkBetween x v A Aᶜ ≤
      (∑ z ∈ A, x z) * (∑ z ∈ C, x z) := by
    have hrow := H.linkBetween_row_decomposition x v A
    rw [hA.linkBetween_self_eq_zero hv x, zero_add] at hrow
    rw [← hrow, linkBetween_eq_rowSum]
    calc
      _ ≤ ∑ z ∈ A, x z * H.pairNeighborhoodMass x v a :=
        Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left (hbest z hz) (hx.1 z))
      _ = _ := by rw [← Finset.sum_mul, H.pairNeighborhoodMass_eq_sum x v a]
  have hcrossLower := linkBetween_cut_lower_of_independent hx hA rfl hmax hv (hstationary v)
  have hmassBC : (∑ z ∈ B, x z) + ∑ z ∈ C, x z = ∑ z ∈ Aᶜ, x z := by
    rw [← Finset.sum_union hBC, hcover]
  have hmassA := Finset.sum_add_sum_compl A x
  rw [hx.2] at hmassA
  refine ⟨{
    first := A
    middle := B
    last := C
    middle_last_disjoint := hBC
    middle_last_union := hcover
    first_independent := hA
    last_independent := hC
    pair_max := hmax
    parameters := {
      density := hdensity
      first_nonneg := Finset.sum_nonneg (fun z _ => hx.1 z)
      middle_nonneg := Finset.sum_nonneg (fun z _ => hx.1 z)
      last_nonneg := Finset.sum_nonneg (fun z _ => hx.1 z)
      mass := by linarith
      cross_lower := hcrossLower.trans hcrossUpper
    }
  }⟩

end SingleSpectrum.RGraph
