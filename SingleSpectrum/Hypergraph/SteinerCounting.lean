/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Steiner

/-! # The exact edge count of a Steiner triple system -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem IsSteinerTripleSystem.twoCovered {P : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) : P.TwoCovered := by
  intro u v huv
  have hc : 0 < (P.edges.filter (fun e => u ∈ e ∧ v ∈ e)).card := by
    change 0 < P.codegree u v
    rw [hP huv]
    decide
  obtain ⟨e, he⟩ := Finset.card_pos.mp hc
  exact ⟨e, (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩

theorem IsSteinerTripleSystem.edge_eq_of_pair {P : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) {u v : V} (huv : u ≠ v)
    {e f : Finset V} (he : e ∈ P.edges) (hf : f ∈ P.edges)
    (hue : u ∈ e) (hve : v ∈ e) (huf : u ∈ f) (hvf : v ∈ f) : e = f := by
  have hc : (P.edges.filter (fun a => u ∈ a ∧ v ∈ a)).card ≤ 1 := (hP huv).le
  exact Finset.card_le_one.mp hc e (Finset.mem_filter.mpr ⟨he, hue, hve⟩)
    f (Finset.mem_filter.mpr ⟨hf, huf, hvf⟩)

variable [Fintype V]

theorem IsSteinerTripleSystem.choose_two_eq_three_mul_edges {P : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) :
    (Fintype.card V).choose 2 = 3 * P.edges.card := by
  have heq : P.edges.biUnion (fun e => e.powersetCard 2) = Finset.univ.powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨e, _, hp⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hp).2⟩
    · intro hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      obtain ⟨e, he, hu, hv⟩ := hP.twoCovered huv
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hu hv
      · simp [huv]
  have hd : (P.edges : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro p hpe hpf
    obtain ⟨hpe, hpc⟩ := Finset.mem_powersetCard.mp hpe
    obtain ⟨hpf, _⟩ := Finset.mem_powersetCard.mp hpf
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hpc
    exact hef (hP.edge_eq_of_pair huv he hf (hpe (by simp)) (hpe (by simp))
      (hpf (by simp)) (hpf (by simp)))
  calc
    (Fintype.card V).choose 2 = (Finset.univ.powersetCard 2 : Finset (Finset V)).card := by simp
    _ = (P.edges.biUnion (fun e => e.powersetCard 2)).card := congrArg Finset.card heq.symm
    _ = ∑ e ∈ P.edges, (e.powersetCard 2).card := Finset.card_biUnion hd
    _ = ∑ _e ∈ P.edges, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [Finset.card_powersetCard, P.uniform e he]
    _ = 3 * P.edges.card := by simp [Nat.mul_comm]

theorem IsSteinerTripleSystem.card_edges_real {P : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) :
    (P.edges.card : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 6 := by
  have hc : ((Fintype.card V).choose 2 : ℝ) = 3 * (P.edges.card : ℝ) := by
    exact_mod_cast hP.choose_two_eq_three_mul_edges
  rw [Nat.cast_choose_two] at hc
  linarith

end SingleSpectrum.RGraph
