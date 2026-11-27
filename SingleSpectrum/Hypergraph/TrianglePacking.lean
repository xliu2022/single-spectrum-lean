/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Sparsity

/-!
# Actual states of triangle removal

A state is a partial triple system. Its residual ordinary graph consists
of the pairs not yet covered. An available triple uses three residual
pairs, so adjoining it preserves codegree one and removes exactly three
pairs. These are deterministic invariants of the actual finite process.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def coveredPairs (P : RGraph 3 V) : Finset (Finset V) :=
  P.edges.biUnion (fun e => e.powersetCard 2)

theorem mem_coveredPairs {P : RGraph 3 V} {p : Finset V} :
    p ∈ P.coveredPairs ↔ p.card=2 ∧ ∃ e ∈ P.edges, p ⊆ e := by
  constructor
  · intro hp
    obtain ⟨e,he,hpe⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(Finset.mem_powersetCard.mp hpe).2,e,he,(Finset.mem_powersetCard.mp hpe).1⟩
  · rintro ⟨hp,e,he,hpe⟩
    exact Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_powersetCard.mpr ⟨hpe,hp⟩⟩

theorem edge_eq_of_codegree_le_one {P : RGraph 3 V} (hP : P.CodegreeLe 1)
    {u v : V} (huv : u ≠ v) {e f : Finset V}
    (he : e ∈ P.edges) (hf : f ∈ P.edges)
    (hue : u ∈ e) (hve : v ∈ e) (huf : u ∈ f) (hvf : v ∈ f) : e=f := by
  exact Finset.card_le_one.mp (hP huv) e (Finset.mem_filter.mpr ⟨he,hue,hve⟩)
    f (Finset.mem_filter.mpr ⟨hf,huf,hvf⟩)

theorem coveredPairs_card {P : RGraph 3 V} (hP : P.CodegreeLe 1) :
    P.coveredPairs.card = 3*P.edges.card := by
  have hd : (P.edges : Set (Finset V)).PairwiseDisjoint (fun e => e.powersetCard 2) := by
    intro e he f hf hef
    apply Finset.disjoint_left.mpr
    intro p hpe hpf
    obtain ⟨hpe,hpc⟩ := Finset.mem_powersetCard.mp hpe
    obtain ⟨hpf,_⟩ := Finset.mem_powersetCard.mp hpf
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hpc
    exact hef (edge_eq_of_codegree_le_one hP huv he hf
      (hpe (by simp)) (hpe (by simp)) (hpf (by simp)) (hpf (by simp)))
  calc
    P.coveredPairs.card = ∑ e ∈ P.edges, (e.powersetCard 2).card := Finset.card_biUnion hd
    _ = ∑ _e ∈ P.edges, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      simp [P.uniform e he]
    _ = 3*P.edges.card := by simp [Nat.mul_comm]

/-- A triple available to the triangle-removal process uses no covered pair. -/
def AvailableTriple (P : RGraph 3 V) (t : Finset V) : Prop :=
  t.card=3 ∧ Disjoint (t.powersetCard 2) P.coveredPairs

instance (P : RGraph 3 V) (t : Finset V) : Decidable (P.AvailableTriple t) :=
  inferInstanceAs (Decidable (t.card = 3 ∧ Disjoint (t.powersetCard 2) P.coveredPairs))

theorem AvailableTriple.not_mem {P : RGraph 3 V} {t : Finset V}
    (ht : P.AvailableTriple t) : t ∉ P.edges := by
  intro hmem
  have hcard : 0 < (t.powersetCard 2).card := by simp [ht.1]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hcard
  have hpP : p ∈ P.coveredPairs := Finset.mem_biUnion.mpr ⟨t,hmem,hp⟩
  exact Finset.disjoint_left.mp ht.2 hp hpP

def insertAvailableTriple (P : RGraph 3 V) (t : Finset V)
    (ht : P.AvailableTriple t) : RGraph 3 V where
  edges := insert t P.edges
  uniform := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ht.1
    · exact P.uniform e he

@[simp] theorem insertAvailableTriple_edges (P : RGraph 3 V) (t : Finset V)
    (ht : P.AvailableTriple t) : (P.insertAvailableTriple t ht).edges = insert t P.edges := rfl

theorem insertAvailableTriple_card (P : RGraph 3 V) (t : Finset V)
    (ht : P.AvailableTriple t) : (P.insertAvailableTriple t ht).edges.card=P.edges.card+1 :=
  Finset.card_insert_of_notMem ht.not_mem

theorem insertAvailableTriple_codegree {P : RGraph 3 V} (hP : P.CodegreeLe 1)
    (t : Finset V) (ht : P.AvailableTriple t) :
    (P.insertAvailableTriple t ht).CodegreeLe 1 := by
  intro u v huv
  change ((insert t P.edges).filter (fun e => u ∈ e ∧ v ∈ e)).card ≤ 1
  rw [Finset.filter_insert]
  by_cases hmem : u ∈ t ∧ v ∈ t
  · have hempty : P.edges.filter (fun e => u ∈ e ∧ v ∈ e)=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hu,hv⟩ := Finset.mem_filter.mp he
      have hp : ({u,v} : Finset V) ∈ t.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hmem,
          by simp [huv]⟩
      have hpP : ({u,v} : Finset V) ∈ P.coveredPairs :=
        mem_coveredPairs.mpr ⟨by simp [huv],e,he,by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hu hv⟩
      exact Finset.disjoint_left.mp ht.2 hp hpP
    simp [hmem, hempty]
  · simp only [hmem,ite_false]
    exact hP huv

theorem coveredPairs_insertAvailableTriple (P : RGraph 3 V) (t : Finset V)
    (ht : P.AvailableTriple t) :
    (P.insertAvailableTriple t ht).coveredPairs = t.powersetCard 2 ∪ P.coveredPairs := by
  simp only [coveredPairs,insertAvailableTriple_edges,Finset.biUnion_insert]

theorem empty_codegree_le (k : ℕ) : (empty : RGraph 3 V).CodegreeLe k := by
  intro u v _
  simp [codegree]

/-- Every actual sequence of available insertions records a linear packing,
with exactly one new triple at each step. -/
theorem trianglePacking_sequence_invariants (P : ℕ → RGraph 3 V) (m : ℕ)
    (hzero : P 0 = empty)
    (hstep : ∀ i, i < m → ∃ t, ∃ ht : (P i).AvailableTriple t,
      P (i + 1) = (P i).insertAvailableTriple t ht) :
    (P m).CodegreeLe 1 ∧ (P m).edges.card = m := by
  induction m with
  | zero =>
    rw [hzero]
    exact ⟨empty_codegree_le 1, rfl⟩
  | succ m ih =>
    obtain ⟨hcodeg, hcard⟩ := ih (fun i hi => hstep i (by omega))
    obtain ⟨t, ht, heq⟩ := hstep m (by omega)
    rw [heq]
    exact ⟨insertAvailableTriple_codegree hcodeg t ht,
      (insertAvailableTriple_card (P m) t ht).trans (by omega)⟩

variable [Fintype V]

def unusedPairs (P : RGraph 3 V) : RGraph 2 V where
  edges := (complete : RGraph 2 V).edges \ P.coveredPairs
  uniform := fun _ hp => mem_complete.mp (Finset.mem_sdiff.mp hp).1

theorem availableTriple_iff_unusedPairs (P : RGraph 3 V) (t : Finset V) :
    P.AvailableTriple t ↔ t.card=3 ∧ t.powersetCard 2 ⊆ P.unusedPairs.edges := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨ht,?_⟩
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨mem_complete.mpr (Finset.mem_powersetCard.mp hp).2,
      fun hpP => Finset.disjoint_left.mp hd hp hpP⟩
  · rintro ⟨ht,hsub⟩
    refine ⟨ht,Finset.disjoint_left.mpr ?_⟩
    intro p hp hpP
    exact (Finset.mem_sdiff.mp (hsub hp)).2 hpP

theorem unusedPairs_card {P : RGraph 3 V} (hP : P.CodegreeLe 1) :
    P.unusedPairs.edges.card+3*P.edges.card=(Fintype.card V).choose 2 := by
  have hsub : P.coveredPairs ⊆ (complete : RGraph 2 V).edges := by
    intro p hp
    exact mem_complete.mpr (mem_coveredPairs.mp hp).1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  simpa only [unusedPairs, coveredPairs_card hP,card_complete_edges] using hcard

theorem unusedPairs_card_real {P : RGraph 3 V} (hP : P.CodegreeLe 1) :
    (P.unusedPairs.edges.card : ℝ) =
      (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1)/2 - 3*(P.edges.card : ℝ) := by
  have hcard : (P.unusedPairs.edges.card : ℝ)+3*(P.edges.card : ℝ)=
      ((Fintype.card V).choose 2 : ℝ) := by exact_mod_cast unusedPairs_card hP
  rw [Nat.cast_choose_two] at hcard
  linarith

/-- The actual residual triangles available at the current state. -/
def availableTriples (P : RGraph 3 V) : RGraph 3 V where
  edges := (complete : RGraph 3 V).edges.filter (fun t => P.AvailableTriple t)
  uniform := fun _ ht => mem_complete.mp (Finset.mem_filter.mp ht).1

@[simp] theorem mem_availableTriples {P : RGraph 3 V} {t : Finset V} :
    t ∈ P.availableTriples.edges ↔ P.AvailableTriple t := by
  simp only [availableTriples,Finset.mem_filter,mem_complete]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

end SingleSpectrum.RGraph
