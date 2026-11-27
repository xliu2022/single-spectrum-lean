/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.BPartition
public import SingleSpectrum.Combinatorics.BLabelWitness

/-! # Growth and boundedness of weighted `B` witnesses

The same exact weighted count both extends each witness and bounds its
order. Together these give a contradiction above Lagrangian `4/9`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  {H : RGraph 3 V} {x : V → ℝ} {δ : ℝ}

abbrev BPartitionData.firstMass (p : BPartitionData H x δ) : ℝ := ∑ v ∈ p.first, x v
abbrev BPartitionData.middleMass (p : BPartitionData H x δ) : ℝ := ∑ v ∈ p.middle, x v
abbrev BPartitionData.lastMass (p : BPartitionData H x δ) : ℝ := ∑ v ∈ p.last, x v

theorem BPartitionData.first_link_lower (p : BPartitionData H x δ)
    (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {v : V} (hv : v ∈ p.first) :
    δ - p.firstMass * (1 - p.firstMass) ≤ H.linkBetween x v p.first p.firstᶜ :=
  linkBetween_cut_lower_of_independent hx p.first_independent rfl p.pair_max hv (hstationary v)

theorem BPartitionData.last_link_lower (p : BPartitionData H x δ)
    (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {v : V} (hv : v ∈ p.last) :
    δ - p.firstMass ^ 2 - 2 * p.middleMass * p.lastMass - p.middleMass ^ 2 ≤
      H.linkBetween x v p.first p.firstᶜ :=
  linkBetween_cut_lower_of_second_independent hx.1 p.middle_last_disjoint
    p.middle_last_union p.last_independent rfl rfl rfl p.pair_max hv (hstationary v)

theorem BPartitionData.first_cross_lower (p : BPartitionData H x δ)
    (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {v : V} (hv : v ∈ p.first) :
    δ - p.firstMass * (1 - p.firstMass) - p.firstMass * p.middleMass ≤
      H.linkBetween x v p.first p.last := by
  have hcut := p.first_link_lower hx hstationary hv
  have hmiddle := H.linkBetween_le_mass_mul_mass hx.1 v p.first p.middle
  rw [← p.middle_last_union,
    linkBetween_union_right H x v p.first p.middle_last_disjoint] at hcut
  linarith

theorem BPartitionData.initial_witness (p : BPartitionData H x δ)
    (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ) :
    Nonempty (BLabelWitness H p.first p.last 2) := by
  obtain ⟨c, hc, ⟨φ⟩⟩ := exists_link_triangle_of_cross_lower hx.1 rfl rfl
    p.parameters.first_pos p.parameters.initial_triangle_margin
    (fun a ha => p.first_cross_lower hx hstationary ha)
  refine ⟨bLabelWitness_of_triangle (fun i => (φ i).val) c
    (fun i => (φ i).property) hc ?_⟩
  intro i j hij
  have he : ({i, j} : Finset (Fin 3)) ∈ (complete : RGraph 2 (Fin 3)).edges := by
    apply mem_complete.mpr
    simp [hij]
  have hh := mem_restrict.mp (φ.map_mem he)
  apply (pair_mem_linkAt_iff H c (φ i).val (φ j).val).mp
  simpa only [Finset.image_insert, Finset.image_singleton] using hh

/-- Lower-bound the total `A`--`C` link count of a labeled witness. -/
theorem BPartitionData.witness_cross_lower (p : BPartitionData H x δ)
    (hB : ¬ Nonempty (Hom fourEdgeB H)) (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {t : ℕ} (w : BLabelWitness H p.first p.last t) :
    ((t : ℝ) + 1) * (δ - p.firstMass * (1 - p.firstMass)) +
      (t : ℝ) * (δ - p.firstMass ^ 2 - 2 * p.middleMass * p.lastMass - p.middleMass ^ 2) -
        ((t : ℝ) + 1) * p.firstMass * p.middleMass ≤
      ∑ i, H.linkBetween x (w.map i) p.first p.last := by
  let E := fun i => H.linkBetween x (w.map i) p.first p.firstᶜ
  have hleft : ((t : ℝ) + 1) * (δ - p.firstMass * (1 - p.firstMass)) ≤
      ∑ i ∈ w.left, E i := by
    calc
      _ = ∑ _i ∈ w.left, (δ - p.firstMass * (1 - p.firstMass)) := by
        simp only [Finset.sum_const, w.left_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => p.first_link_lower hx hstationary (w.left_mem i hi))
  have hright : (t : ℝ) *
      (δ - p.firstMass ^ 2 - 2 * p.middleMass * p.lastMass - p.middleMass ^ 2) ≤
      ∑ i ∈ w.right, E i := by
    calc
      _ = ∑ _i ∈ w.right,
          (δ - p.firstMass ^ 2 - 2 * p.middleMass * p.lastMass - p.middleMass ^ 2) := by
        simp only [Finset.sum_const, w.right_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i hi => p.last_link_lower hx hstationary (w.right_mem i hi))
  have hparts : (∑ i ∈ w.left, E i) + (∑ i ∈ w.right, E i) = ∑ i, E i := by
    rw [← Finset.sum_union w.disjoint, w.partition]
  have hmiddle := sum_linkBetween_labels_le_of_noHom hB hx.1 w.map (t + 1)
    (fun S hS => w.large_image S (by omega)) p.first p.middle
  simp only [Nat.cast_add, Nat.cast_one] at hmiddle
  have hterm (i : w.Label) : E i = H.linkBetween x (w.map i) p.first p.middle +
      H.linkBetween x (w.map i) p.first p.last := by
    dsimp [E]
    rw [← p.middle_last_union,
      linkBetween_union_right H x (w.map i) p.first p.middle_last_disjoint]
  have hsplit : (∑ i, E i) = (∑ i, H.linkBetween x (w.map i) p.first p.middle) +
      ∑ i, H.linkBetween x (w.map i) p.first p.last := by
    simp_rw [hterm]
    exact Finset.sum_add_distrib
  linarith

theorem BPartitionData.witness_order_bound (p : BPartitionData H x δ)
    (hB : ¬ Nonempty (Hom fourEdgeB H)) (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {t : ℕ} (w : BLabelWitness H p.first p.last t) :
    (t : ℝ) * (2 * δ - 1 + p.lastMass ^ 2) < p.firstMass * p.lastMass := by
  have hlow := p.witness_cross_lower hB hx hstationary w
  have hup := sum_linkBetween_labels_le_of_noHom hB hx.1 w.map (t + 1)
    (fun S hS => w.large_image S (by omega)) p.first p.last
  simp only [Nat.cast_add, Nat.cast_one] at hup
  exact p.parameters.witness_order_bound (hlow.trans hup)

theorem BPartitionData.next_witness (p : BPartitionData H x δ)
    (hB : ¬ Nonempty (Hom fourEdgeB H)) (hx : x ∈ probabilitySimplex V)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ)
    {t : ℕ} (w : BLabelWitness H p.first p.last t) :
    Nonempty (BLabelWitness H p.first p.last (t + 1)) := by
  classical
  have hex : ∃ u ∈ p.first, ∃ v ∈ p.last, t + 1 ≤
      (Finset.univ.filter (fun i : w.Label => H.tripleAdjacent u v (w.map i))).card := by
    by_contra hn
    push Not at hn
    have hcount (u : V) (hu : u ∈ p.first) (v : V) (hv : v ∈ p.last) :
        (Finset.univ.filter (fun i : w.Label => H.tripleAdjacent u v (w.map i))).card ≤ t := by
      have hh := hn u hu v hv
      omega
    have hup := sum_linkBetween_labels_le H hx.1 w.map p.first p.last t hcount
    have hlow := p.witness_cross_lower hB hx hstationary w
    exact p.parameters.no_nonextension_bound (by positivity : (0 : ℝ) ≤ t) (hlow.trans hup)
  obtain ⟨u, hu, v, hv, hlarge⟩ := hex
  exact w.extend hu hv hlarge

/-- The exact weighted form of the Füredi--Pikhurko--Simonovits contradiction. -/
theorem not_stationary_above_four_ninths_of_no_fourEdgeB
    (hB : ¬ Nonempty (Hom fourEdgeB H)) (hx : x ∈ probabilitySimplex V)
    (hdensity : 4 / 9 < δ)
    (hstationary : ∀ v, H.linkBetween x v Finset.univ Finset.univ = δ) : False := by
  classical
  obtain ⟨p⟩ := exists_bPartitionData hB hx hdensity hstationary
  have hex (n : ℕ) : Nonempty (BLabelWitness H p.first p.last (n + 2)) := by
    induction n with
    | zero => exact p.initial_witness hx hstationary
    | succ n ih =>
      obtain ⟨w⟩ := ih
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p.next_witness hB hx hstationary w
  obtain ⟨n, hn⟩ := exists_nat_gt
    (p.firstMass * p.lastMass / (2 * δ - 1 + p.lastMass ^ 2))
  obtain ⟨w⟩ := hex n
  have hb := p.witness_order_bound hB hx hstationary w
  have hQ := p.parameters.growth_pos
  have hm := (div_lt_iff₀ hQ).mp hn
  simp only [Nat.cast_add, Nat.cast_ofNat] at hb
  nlinarith

end SingleSpectrum.RGraph
