/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.JFree

/-! # Independent pair neighborhoods in a `B`-homomorphism-free graph -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

theorem tripleAdjacent_cycle (H : RGraph 3 V) (a b c : V) :
    H.tripleAdjacent a b c ↔ H.tripleAdjacent b c a :=
  (H.tripleAdjacent_swap_left a b c).trans (H.tripleAdjacent_swap_right b a c)

def IndependentOn {r : ℕ} (H : RGraph r V) (s : Finset V) : Prop :=
  ∀ e ∈ H.edges, ¬ e ⊆ s

theorem IndependentOn.mono {r : ℕ} {H : RGraph r V} {s t : Finset V}
    (ht : H.IndependentOn t) (hst : s ⊆ t) : H.IndependentOn s := by
  intro e he hes
  exact ht e he (hes.trans hst)

theorem IndependentOn.no_triple {H : RGraph 3 V} {s : Finset V}
    (hs : H.IndependentOn s) {a b c : V} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    ¬ H.tripleAdjacent a b c := by
  intro he
  exact hs _ he (by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro ha (And.intro hb hc))

theorem no_fourEdgeB_configuration {H : RGraph 3 V}
    (hB : ¬ Nonempty (Hom fourEdgeB H)) {u v a b c : V}
    (h₀ : H.tripleAdjacent a b c) (h₁ : H.tripleAdjacent u v a)
    (h₂ : H.tripleAdjacent u v b) (h₃ : H.tripleAdjacent u v c) : False := by
  apply hB
  refine ⟨{ toFun := ![u, v, a, b, c], map_edge := ?_ }⟩
  intro e he
  simp only [fourEdgeB, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · simpa [tripleAdjacent] using h₁
  · simpa [tripleAdjacent] using h₂
  · simpa [tripleAdjacent] using h₃
  · simpa [tripleAdjacent] using h₀

variable [Fintype V]

def pairNeighborhood (H : RGraph 3 V) (u v : V) : Finset V :=
  Finset.univ.filter (H.tripleAdjacent u v)

@[simp] theorem mem_pairNeighborhood (H : RGraph 3 V) (u v w : V) :
    w ∈ H.pairNeighborhood u v ↔ H.tripleAdjacent u v w := by
  simp [pairNeighborhood]

theorem pairNeighborhood_independent {H : RGraph 3 V}
    (hB : ¬ Nonempty (Hom fourEdgeB H)) (u v : V) :
    H.IndependentOn (H.pairNeighborhood u v) := by
  intro e he hsub
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp (H.uniform e he)
  exact no_fourEdgeB_configuration hB he
    ((mem_pairNeighborhood H u v a).mp (hsub (by simp)))
    ((mem_pairNeighborhood H u v b).mp (hsub (by simp)))
    ((mem_pairNeighborhood H u v c).mp (hsub (by simp)))

theorem pairNeighborhoodMass_eq_sum (H : RGraph 3 V) (x : V → ℝ) (u v : V) :
    H.pairNeighborhoodMass x u v = ∑ w ∈ H.pairNeighborhood u v, x w := by
  simp only [pairNeighborhoodMass, pairNeighborhood, Finset.sum_filter]

theorem pairNeighborhoodMass_symm (H : RGraph 3 V) (x : V → ℝ) (u v : V) :
    H.pairNeighborhoodMass x u v = H.pairNeighborhoodMass x v u := by
  unfold pairNeighborhoodMass
  simp_rw [H.tripleAdjacent_swap_left u v]

/-- If every sufficiently large label set has an edge in its image, a
pair neighborhood can contain at most the allowed number of labels.
Repeated labels are counted with their multiplicity. -/
theorem card_adjacent_labels_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : RGraph 3 V} (hB : ¬ Nonempty (Hom fourEdgeB H))
    (f : I → V) (m : ℕ)
    (hcover : ∀ S : Finset I, m + 1 ≤ S.card → ∃ e ∈ H.edges, e ⊆ S.image f)
    (u v : V) :
    (Finset.univ.filter (fun i => H.tripleAdjacent u v (f i))).card ≤ m := by
  by_contra hn
  obtain ⟨e, he, hes⟩ := hcover
    (Finset.univ.filter (fun i => H.tripleAdjacent u v (f i))) (by omega)
  apply pairNeighborhood_independent hB u v e he
  intro w hw
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hes hw)
  exact (mem_pairNeighborhood H u v (f i)).mpr (Finset.mem_filter.mp hi).2

end SingleSpectrum.RGraph
