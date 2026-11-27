/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Sparsity

/-! # Steiner triple systems and unions of two systems -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

/-- Every pair of distinct vertices belongs to exactly one triple. -/
def IsSteinerTripleSystem (P : RGraph 3 V) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → P.codegree u v = 1

theorem IsSteinerTripleSystem.codegree_le_one {P : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) : P.CodegreeLe 1 :=
  fun _ _ huv => (hP huv).le

def edgeUnion {r : ℕ} (P Q : RGraph r V) : RGraph r V where
  edges := P.edges ∪ Q.edges
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact P.uniform e h
    · exact Q.uniform e h

@[simp] theorem edgeUnion_edges {r : ℕ} (P Q : RGraph r V) :
    (P.edgeUnion Q).edges = P.edges ∪ Q.edges := rfl

theorem codegree_edgeUnion_le (P Q : RGraph 3 V) (u v : V) :
    (P.edgeUnion Q).codegree u v ≤ P.codegree u v + Q.codegree u v := by
  unfold codegree
  rw [edgeUnion_edges, Finset.filter_union]
  exact Finset.card_union_le _ _

theorem IsSteinerTripleSystem.codegree_edgeUnion_le_two {P Q : RGraph 3 V}
    (hP : P.IsSteinerTripleSystem) (hQ : Q.IsSteinerTripleSystem) :
    (P.edgeUnion Q).CodegreeLe 2 := by
  intro u v huv
  simpa only [hP huv,hQ huv] using codegree_edgeUnion_le P Q u v

end SingleSpectrum.RGraph
