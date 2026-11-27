/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.RecoveryCounting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.Tuple.Basic

/-! # The finite majority-obstruction pattern

After the three majority rows fail to have distinct representatives, their
leaf columns have the form `(mᵢ,mᵢ,nᵢ)`.  This module proves the counting
contradiction for that actual finite pattern.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

def RecoveryRowsDistinct (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

instance (i j k : Fin 3) : Decidable (RecoveryRowsDistinct i j k) := inferInstanceAs
  (Decidable (i ≠ j ∧ i ≠ k ∧ j ≠ k))

theorem recovery_other_rows (i : Fin 3) : ∃ j k, RecoveryRowsDistinct i j k := by
  revert i
  decide

theorem recovery_rows_univ {i j k : Fin 3} (h : RecoveryRowsDistinct i j k) :
    ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
  apply Finset.eq_univ_of_card
  simp [h.1, h.2.1, h.2.2]

def recoveryBaseEdge (m n : Fin 3 → V) (i : Fin 3) : Finset V :=
  insert (n i) ((Finset.univ.erase i).image m)

def recoveryBaseEdges (m n : Fin 3 → V) : Finset (Finset V) :=
  Finset.univ.image (recoveryBaseEdge m n)

abbrev RecoveryHeadIndex := Fin 3 × Fin 3 × Fin 3 × Bool

def recoveryHeadIndices : Finset RecoveryHeadIndex :=
  Finset.univ.filter (fun p => RecoveryRowsDistinct p.1 p.2.1 p.2.2.1)

def recoveryHeadEdge (a b m n : Fin 3 → V) (p : RecoveryHeadIndex) : Finset V :=
  {a p.1, b p.2.1, if p.2.2.2 then n p.2.2.1 else m p.2.2.1}

def recoveryHeadEdges (a b m n : Fin 3 → V) : Finset (Finset V) :=
  recoveryHeadIndices.image (recoveryHeadEdge a b m n)

def recoveryTableEdges (a b m n : Fin 3 → V) : Finset (Finset V) :=
  recoveryBaseEdges m n ∪ recoveryHeadEdges a b m n

def recoveryLeafSet (m n : Fin 3 → V) : Finset V :=
  Finset.univ.image m ∪ Finset.univ.image n

theorem recoveryBaseEdge_eq {m n : Fin 3 → V} {i j k : Fin 3}
    (h : RecoveryRowsDistinct i j k) : recoveryBaseEdge m n i = {n i, m j, m k} := by
  have he : (Finset.univ : Finset (Fin 3)).erase i = {j, k} := by
    rw [← recovery_rows_univ h]
    simp [h.1, h.2.1]
  simp [recoveryBaseEdge, he]

theorem recoveryBaseEdge_mem (m n : Fin 3 → V) (i : Fin 3) :
    recoveryBaseEdge m n i ∈ recoveryBaseEdges m n :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem recoveryHeadEdge_mem (a b m n : Fin 3 → V) {i j k : Fin 3}
    (h : RecoveryRowsDistinct i j k) (t : Bool) :
    {a i, b j, if t then n k else m k} ∈ recoveryHeadEdges a b m n := by
  exact Finset.mem_image.mpr ⟨(i, j, k, t), by simp [recoveryHeadIndices, h], rfl⟩

@[simp] theorem recovery_m_mem_leaf (m n : Fin 3 → V) (i : Fin 3) :
    m i ∈ recoveryLeafSet m n := by simp [recoveryLeafSet]

@[simp] theorem recovery_n_mem_leaf (m n : Fin 3 → V) (i : Fin 3) :
    n i ∈ recoveryLeafSet m n := by simp [recoveryLeafSet]

theorem recoveryLeafSet_card_le (m n : Fin 3 → V) : (recoveryLeafSet m n).card ≤ 6 := by
  have h1 : (Finset.univ.image m).card ≤ 3 := by
    simpa using (Finset.card_image_le : (Finset.univ.image m).card ≤ (Finset.univ : Finset (Fin 3)).card)
  have h2 : (Finset.univ.image n).card ≤ 3 := by
    simpa using (Finset.card_image_le : (Finset.univ.image n).card ≤ (Finset.univ : Finset (Fin 3)).card)
  exact (Finset.card_union_le _ _).trans (by omega)

theorem recoveryBaseEdge_subset_leaf (m n : Fin 3 → V) (i : Fin 3) :
    recoveryBaseEdge m n i ⊆ recoveryLeafSet m n := by
  apply Finset.insert_subset_iff.mpr
  refine ⟨recovery_n_mem_leaf m n i, ?_⟩
  intro v hv
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  exact recovery_m_mem_leaf m n j

theorem recoveryBaseEdge_omits_own_majority {m n : Fin 3 → V}
    (hm : Function.Injective m) (hnm : ∀ i j, n i ≠ m j) (i : Fin 3) :
    m i ∉ recoveryBaseEdge m n i := by
  intro h
  rcases Finset.mem_insert.mp h with h | h
  · exact hnm i i h.symm
  · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hj).1 (hm hji)

theorem recoveryBaseEdges_card {m n : Fin 3 → V}
    (hm : Function.Injective m) (hnm : ∀ i j, n i ≠ m j) :
    (recoveryBaseEdges m n).card = 3 := by
  have hi : Function.Injective (recoveryBaseEdge m n) := by
    intro i j hij
    by_contra hne
    have hmi : m i ∈ recoveryBaseEdge m n j := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨i, by simp [hne], rfl⟩
    rw [← hij] at hmi
    exact recoveryBaseEdge_omits_own_majority hm hnm i hmi
  simp [recoveryBaseEdges, Finset.card_image_of_injective _ hi]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The small Hall alternative for three subsets of three columns. -/
theorem recovery_majority_columns_certificate :
    ∀ A : Fin 3 → Finset (Fin 3), (∀ i, 2 ≤ (A i).card) →
      (∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ i, f i ∈ A i) ∨
      (∃ c : Fin 3, ∀ i, A i = Finset.univ.erase c) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
/-- The 64 possible choices of old leaf values for the six heads. -/
theorem recovery_old_heads_certificate :
    ∀ a b : Fin 3 → Bool,
      (Finset.univ.image (fun i : Fin 3 => (i, false))) ∈
        recoveryTableEdges (fun i => (i, a i)) (fun i => (i, b i))
          (fun i => (i, false)) (fun i => (i, true)) ∨
      5 ≤ (recoveryTableEdges (fun i => (i, a i)) (fun i => (i, b i))
        (fun i => (i, false)) (fun i => (i, true))).card := by
  decide

theorem recoveryTableEdges_map {W : Type*} [DecidableEq W] (f : V → W)
    (a b m n : Fin 3 → V) :
    recoveryTableEdges (f ∘ a) (f ∘ b) (f ∘ m) (f ∘ n) =
      (recoveryTableEdges a b m n).image (fun e => e.image f) := by
  unfold recoveryTableEdges recoveryBaseEdges recoveryHeadEdges
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  apply congrArg₂ (fun (s t : Finset (Finset W)) => s ∪ t)
  · apply Finset.image_congr
    intro i _
    simp [recoveryBaseEdge, Finset.image_image, Function.comp_def]
  · apply Finset.image_congr
    intro p _
    cases ht : p.2.2.2 <;> simp [recoveryHeadEdge, ht]

end SingleSpectrum.RGraph
