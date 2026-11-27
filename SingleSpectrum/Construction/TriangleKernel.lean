/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.TriangleRemovalCounting
public import SingleSpectrum.Analysis.TriangleProcessParameters
public import SingleSpectrum.Probability.FiniteHistorySupport

/-!
# The actual stopped triangle-removal kernel

The state is a partial triple system. A good state has codegree one,
exactly as many selected triples as elapsed steps, and the tracked common
neighbor estimates. A step chooses uniformly among its available triples.
If the state is not good, it stays fixed. Its edge count then lags behind
the next time index, so the process cannot restart after stopping.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

def TriangleStateGood {N : ℕ} (t : ℕ) (P : RGraph 3 (Fin N)) : Prop :=
  P.CodegreeLe 1 ∧ P.edges.card=t ∧ ∀ u v : Fin N, u ≠ v →
    |(P.unusedPairs.commonNeighborCount u v : ℝ)-
      (N : ℝ)*(triangleRemovalDensity N t)^2| ≤ (N : ℝ)/100000000

theorem TriangleStateGood.edge_count {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hN : 0 < N) :
    (P.unusedPairs.edges.card : ℝ)=
      ((N : ℝ)^2*triangleRemovalDensity N t-(N : ℝ))/2 := by
  rw [RGraph.unusedPairs_card_real hP.1,hP.2.1]
  simp only [Fintype.card_fin,triangleRemovalDensity]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hN']
  ring

theorem TriangleStateGood.triangle_count_lower {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hN : 10000 ≤ N)
    (hp : (1:ℝ)/100 ≤ triangleRemovalDensity N t ∧ triangleRemovalDensity N t ≤ 1) :
    (N : ℝ)^3/100000000 ≤ (P.availableTriples.edges.card : ℝ) := by
  rw [RGraph.availableTriples_eq_triangles_unusedPairs]
  apply triangle_count_lower_bound (by exact_mod_cast hN) hp
    ⟨by positivity,le_rfl⟩ (hP.edge_count (by omega))
  constructor
  · apply P.unusedPairs.card_triangles_lower_of_commonNeighborCount
    intro u v huv
    have h := (abs_le.mp (hP.2.2 u v huv)).1
    linarith
  · apply P.unusedPairs.card_triangles_upper_of_commonNeighborCount
    intro u v huv
    have h := (abs_le.mp (hP.2.2 u v huv)).2
    linarith

theorem TriangleStateGood.available_nonempty {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hN : 10000 ≤ N)
    (hp : (1:ℝ)/100 ≤ triangleRemovalDensity N t ∧ triangleRemovalDensity N t ≤ 1) :
    P.availableTriples.edges.Nonempty := by
  apply Finset.card_pos.mp
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos : (0:ℝ) < P.availableTriples.edges.card :=
    (by positivity : (0:ℝ) < (N : ℝ)^3/100000000).trans_le (hP.triangle_count_lower hN hp)
  exact_mod_cast hpos

noncomputable def insertTripleIfAvailable {N : ℕ} (P : RGraph 3 (Fin N))
    (e : Finset (Fin N)) : RGraph 3 (Fin N) := by
  classical
  exact if he : P.AvailableTriple e then P.insertAvailableTriple e he else P

theorem insertTripleIfAvailable_eq {N : ℕ} (P : RGraph 3 (Fin N))
    (e : Finset (Fin N)) (he : P.AvailableTriple e) :
    insertTripleIfAvailable P e=P.insertAvailableTriple e he := by
  simp only [insertTripleIfAvailable,dite_eq_left he]

noncomputable def triangleKernel {N : ℕ} (t : ℕ) (P : RGraph 3 (Fin N)) :
    FiniteLaw (RGraph 3 (Fin N)) := by
  classical
  exact if hP : TriangleStateGood t P ∧ P.availableTriples.edges.Nonempty then
    (FiniteLaw.uniformOn P.availableTriples.edges hP.2).map (insertTripleIfAvailable P)
    else FiniteLaw.pointMass P

theorem triangleKernel_of_good {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hne : P.availableTriples.edges.Nonempty) :
    triangleKernel t P=
      (FiniteLaw.uniformOn P.availableTriples.edges hne).map (insertTripleIfAvailable P) := by
  simp only [triangleKernel,dite_eq_left (And.intro hP hne)]

theorem triangleKernel_of_not_good {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : ¬ TriangleStateGood t P) : triangleKernel t P=FiniteLaw.pointMass P := by
  simp [triangleKernel,hP]

private theorem uniformOn_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {s : Finset Ω} {hs : s.Nonempty} {a : Ω}
    (ha : (FiniteLaw.uniformOn s hs).weight a ≠ 0) : a ∈ s := by
  by_contra h
  exact ha (by simp [FiniteLaw.uniformOn,h])

theorem triangleKernel_support {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hQ : (triangleKernel t P).weight Q ≠ 0) :
    Q=P ∨ TriangleStateGood t P ∧ ∃ e, ∃ he : P.AvailableTriple e,
      Q=P.insertAvailableTriple e he := by
  classical
  by_cases hP : TriangleStateGood t P ∧ P.availableTriples.edges.Nonempty
  · rw [triangleKernel_of_good hP.1 hP.2] at hQ
    obtain ⟨e,he,heq⟩ := FiniteLaw.map_weight_ne_zero _ _ _ hQ
    have heP : P.AvailableTriple e := RGraph.mem_availableTriples.mp (uniformOn_support he)
    exact Or.inr ⟨hP.1,e,heP,heq.symm.trans (insertTripleIfAvailable_eq P e heP)⟩
  · have hk : triangleKernel t P=FiniteLaw.pointMass P := by
      simp only [triangleKernel,dite_eq_right hP]
    rw [hk] at hQ
    exact Or.inl (FiniteLaw.pointMass_weight_ne_zero _ _ hQ)

theorem triangleKernel_support_of_good {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hne : P.availableTriples.edges.Nonempty)
    (hQ : (triangleKernel t P).weight Q ≠ 0) :
    ∃ e, ∃ he : P.AvailableTriple e, Q=P.insertAvailableTriple e he := by
  rw [triangleKernel_of_good hP hne] at hQ
  obtain ⟨e,he,heq⟩ := FiniteLaw.map_weight_ne_zero _ _ _ hQ
  have heP : P.AvailableTriple e := RGraph.mem_availableTriples.mp (uniformOn_support he)
  exact ⟨e,heP,heq.symm.trans (insertTripleIfAvailable_eq P e heP)⟩

theorem triangleKernel_preserves_codegree {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hP : P.CodegreeLe 1) (hQ : (triangleKernel t P).weight Q ≠ 0) : Q.CodegreeLe 1 := by
  rcases triangleKernel_support hQ with rfl | ⟨_,e,he,rfl⟩
  · exact hP
  · exact RGraph.insertAvailableTriple_codegree hP e he

theorem triangleKernel_adds_at_most_one {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hQ : (triangleKernel t P).weight Q ≠ 0) : (Q.edges \ P.edges).card ≤ 1 := by
  rcases triangleKernel_support hQ with rfl | ⟨_,e,he,rfl⟩
  · simp
  · simp [RGraph.insertAvailableTriple_edges,he.not_mem]

theorem triangleKernel_card_of_good {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hne : P.availableTriples.edges.Nonempty)
    (hQ : (triangleKernel t P).weight Q ≠ 0) : Q.edges.card=t+1 := by
  obtain ⟨e,he,rfl⟩ := triangleKernel_support_of_good hP hne hQ
  rw [RGraph.insertAvailableTriple_card,hP.2.1]

def triangleObservable {N : ℕ} (u v : Fin N) (P : RGraph 3 (Fin N)) : ℝ :=
  (P.unusedPairs.commonNeighborCount u v : ℝ)

theorem triangleObservable_insert {N : ℕ} (u v : Fin N) (P : RGraph 3 (Fin N))
    (e : Finset (Fin N)) (he : P.AvailableTriple e) :
    triangleObservable u v (P.insertAvailableTriple e he)=
      ((P.unusedPairs.removeTriangle e).commonNeighborCount u v : ℝ) := by
  rw [triangleObservable,RGraph.unusedPairs_insertAvailableTriple]

theorem triangleKernel_jump_bound {N t : ℕ} {P Q : RGraph 3 (Fin N)}
    (hQ : (triangleKernel t P).weight Q ≠ 0) (u v : Fin N) :
    |triangleObservable u v Q-triangleObservable u v P| ≤ 2 := by
  rcases triangleKernel_support hQ with rfl | ⟨_,e,he,rfl⟩
  · simp
  · rw [triangleObservable_insert]
    have htri : e ∈ P.unusedPairs.triangles.edges := by
      rw [← RGraph.availableTriples_eq_triangles_unusedPairs]
      exact RGraph.mem_availableTriples.mpr he
    exact P.unusedPairs.commonNeighborCount_remove_abs_sub_le_two htri u v

end SingleSpectrum
