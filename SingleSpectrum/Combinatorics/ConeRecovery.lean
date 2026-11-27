/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.RecoveryLocal
public import SingleSpectrum.Hypergraph.Shadow
public import SingleSpectrum.Hypergraph.SmallConfigurations
public import Mathlib.Data.Fin.VecNotation

/-! # Majority recovery from a product with `B`

This is Lemma 3.4, using the actual four-edge hypergraph `fourEdgeB`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

/-- The repeated value of a three-entry row, with a fixed default for a row
whose entries are all distinct. -/
def recoveryMajority (x : Fin 3 → V) : V :=
  if x 0 = x 1 then x 0 else if x 0 = x 2 then x 0 else x 1

theorem recoveryMajority_witness {x : Fin 3 → V}
    (hx : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) :
    ∃ j k : Fin 3, j ≠ k ∧ x j = recoveryMajority x ∧ x k = recoveryMajority x := by
  by_cases h01 : x 0 = x 1
  · exact ⟨0, 1, by decide, by simp [recoveryMajority, h01], by simp [recoveryMajority, h01]⟩
  · by_cases h02 : x 0 = x 2
    · exact ⟨0, 2, by decide, by simp [recoveryMajority, h02],
        by simp [recoveryMajority, h02]⟩
    · have h12 : x 1 = x 2 := hx.resolve_left h01 |>.resolve_left h02
      exact ⟨1, 2, by decide, by simp [recoveryMajority, h01, h02],
        by simp [recoveryMajority, h02, h12]⟩

theorem recoveryMajority_count {x : Fin 3 → V}
    (hx : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2) :
    2 ≤ (Finset.univ.filter (fun j => x j = recoveryMajority x)).card := by
  obtain ⟨j, k, hjk, hj, hk⟩ := recoveryMajority_witness hx
  have hsub : ({j, k} : Finset (Fin 3)) ⊆
      Finset.univ.filter (fun j => x j = recoveryMajority x) := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp_all
  simpa [hjk] using Finset.card_le_card hsub

theorem recovery_assign_three_rows :
    ∀ i j k c r s : Fin 3, RecoveryRowsDistinct i j k → RecoveryRowsDistinct c r s →
      ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ f i = c ∧ f j = r ∧ f k = s := by
  intro i j k c r s hrows hcols
  let f : Fin 3 → Fin 3 := fun v => if v = i then c else if v = j then r else s
  refine ⟨f, ?_, by simp [f], by simp [f, hrows.1.symm],
    by simp [f, hrows.2.1.symm, hrows.2.2.symm]⟩
  intro x y hxy
  have hx : x = i ∨ x = j ∨ x = k := by
    have hh : x ∈ ({i, j, k} : Finset (Fin 3)) := by rw [recovery_rows_univ hrows]; simp
    simpa using hh
  have hy : y = i ∨ y = j ∨ y = k := by
    have hh : y ∈ ({i, j, k} : Finset (Fin 3)) := by rw [recovery_rows_univ hrows]; simp
    simpa using hh
  obtain ⟨hij, hik, hjk⟩ := hrows
  obtain ⟨hcr, hcs, hrs⟩ := hcols
  have hji := Ne.symm hij
  have hki := Ne.symm hik
  have hkj := Ne.symm hjk
  have hrc := Ne.symm hcr
  have hsc := Ne.symm hcs
  have hsr := Ne.symm hrs
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [f]

/-- Every row has a majority because the three leaf entries share a pair of
neighbors formed by the other two rows' heads. -/
theorem recovery_row_repeats {Q : RGraph 3 V} (hQ : Q.CodegreeLe 2)
    {a b : Fin 3 → V} {L : Fin 3 → Fin 3 → V}
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Fin 3,
      {a i, b j, L k t} ∈ Q.edges) (i : Fin 3) :
    L i 0 = L i 1 ∨ L i 0 = L i 2 ∨ L i 1 = L i 2 := by
  obtain ⟨j, k, hd⟩ := recovery_other_rows i
  have hd' : RecoveryRowsDistinct j k i := ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  exact hQ.recovery_three_neighbors (hhead j k i hd' 0) (hhead j k i hd' 1)
    (hhead j k i hd' 2)

/-- The three row majorities form an edge in every admissible product table. -/
theorem recovery_table_majority_edge {Q : RGraph 3 V} (hQ : Q.LocallyAdmissible 12)
    {a b : Fin 3 → V} {L : Fin 3 → Fin 3 → V}
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Fin 3,
      {a i, b j, L k t} ∈ Q.edges)
    (hleaf : ∀ f : Fin 3 → Fin 3, Function.Injective f →
      Finset.univ.image (fun i => L i (f i)) ∈ Q.edges) :
    Finset.univ.image (fun i => recoveryMajority (L i)) ∈ Q.edges := by
  classical
  let m := fun i => recoveryMajority (L i)
  let A := fun i => Finset.univ.filter (fun j => L i j = m i)
  have hAcard (i : Fin 3) : 2 ≤ (A i).card :=
    recoveryMajority_count (recovery_row_repeats hQ.1 hhead i)
  rcases recovery_majority_columns_certificate A hAcard with ⟨f, hf, hfm⟩ | ⟨c, hc⟩
  · have he := hleaf f hf
    have him : Finset.univ.image (fun i => L i (f i)) = Finset.univ.image m := by
      apply Finset.image_congr
      intro i _
      exact (Finset.mem_filter.mp (hfm i)).2
    exact him ▸ he
  · let n := fun i => L i c
    have hnc (i : Fin 3) : n i ≠ m i := by
      intro h
      have hmem : c ∈ A i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hc i] at hmem
      exact Finset.notMem_erase c _ hmem
    have hmajor (i j : Fin 3) (hj : j ≠ c) : L i j = m i := by
      have hmem : j ∈ A i := by rw [hc i]; simp [hj]
      exact (Finset.mem_filter.mp hmem).2
    obtain ⟨r, s, hcols⟩ := recovery_other_rows c
    have hbase (i : Fin 3) : recoveryBaseEdge m n i ∈ Q.edges := by
      obtain ⟨j, k, hrows⟩ := recovery_other_rows i
      obtain ⟨f, hf, hfi, hfj, hfk⟩ := recovery_assign_three_rows i j k c r s hrows hcols
      have he := hleaf f hf
      rw [← recovery_rows_univ hrows, Finset.image_insert, Finset.image_insert,
        Finset.image_singleton, hfi, hfj, hfk,
        hmajor j r hcols.1.symm, hmajor k s hcols.2.1.symm] at he
      rw [recoveryBaseEdge_eq hrows]
      exact he
    have hm : Function.Injective m := by
      intro i j hij
      by_contra hne
      obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 3)
      have he := hbase k
      rw [recoveryBaseEdge_eq ⟨hki, hkj, hne⟩] at he
      exact (triple_edge_distinct he).2.2 hij
    have hnm (i j : Fin 3) : n i ≠ m j := by
      by_cases hij : i = j
      · simpa [hij] using hnc j
      · obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 3)
        have he := hbase i
        rw [recoveryBaseEdge_eq ⟨hij, hki.symm, hkj.symm⟩] at he
        exact (triple_edge_distinct he).1
    apply recovery_pattern_forces_majority hQ hm hnm hbase
    intro i j k hd t
    cases t
    · simpa only [Bool.false_eq_true, ↓reduceIte, hmajor k r hcols.1.symm] using hhead i j k hd r
    · exact hhead i j k hd c

/-- The three leaf columns of the paper's `B`, in zero-based labels. -/
def recoveryLeafColumn (j : Fin 3) : Fin 5 := Fin.natAdd 2 j

theorem recovery_B_head_edge (j : Fin 3) :
    ({0, 1, recoveryLeafColumn j} : Finset (Fin 5)) ∈ fourEdgeB.edges := by
  revert j
  decide

theorem recovery_B_leaf_edge (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    ({recoveryLeafColumn (f 0), recoveryLeafColumn (f 1), recoveryLeafColumn (f 2)} :
      Finset (Fin 5)) ∈ fourEdgeB.edges := by
  revert f
  decide

theorem recovery_B_leaf_edge_distinct (i j k : Fin 3) (h : RecoveryRowsDistinct i j k) :
    ({recoveryLeafColumn i, recoveryLeafColumn j, recoveryLeafColumn k} :
      Finset (Fin 5)) ∈ fourEdgeB.edges := by
  revert i j k
  decide

theorem recovery_enumerate_edge {X : RGraph 3 V} {e : Finset V} (he : e ∈ X.edges) :
    ∃ x : Fin 3 → V, Finset.univ.image x = e := by
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp (X.uniform e he)
  refine ⟨![a, b, c], ?_⟩
  have hU : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  simp [hU]

section ActualProduct

variable [Fintype V] {W : Type*} [DecidableEq W]
variable {X : RGraph 3 V} {Q : RGraph 3 W}

theorem Hom.recovery_table_heads (h : Hom (X.prod fourEdgeB) Q)
    {x : Fin 3 → V} (hx : Finset.univ.image x ∈ X.edges)
    (i j k : Fin 3) (hd : RecoveryRowsDistinct i j k) (t : Fin 3) :
    {h (x i, 0), h (x j, 1), h (x k, recoveryLeafColumn t)} ∈ Q.edges := by
  have heX : {x i, x j, x k} ∈ X.edges := by
    have he := hx
    rw [← recovery_rows_univ hd] at he
    simpa using he
  have he := h.map_edge _ (triple_mem_prod heX (recovery_B_head_edge t))
  change {h.toFun (x i, 0), h.toFun (x j, 1), h.toFun (x k, recoveryLeafColumn t)} ∈ Q.edges
  simpa using he

theorem Hom.recovery_table_leaves (h : Hom (X.prod fourEdgeB) Q)
    {x : Fin 3 → V} (hx : Finset.univ.image x ∈ X.edges)
    (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    Finset.univ.image (fun i => h (x i, recoveryLeafColumn (f i))) ∈ Q.edges := by
  have hU : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have heX : {x 0, x 1, x 2} ∈ X.edges := by simpa [hU] using hx
  have he := h.map_edge _ (triple_mem_prod heX (recovery_B_leaf_edge f hf))
  rw [hU]
  simp only [Finset.image_insert, Finset.image_singleton]
  change {h.toFun (x 0, recoveryLeafColumn (f 0)), h.toFun (x 1, recoveryLeafColumn (f 1)),
    h.toFun (x 2, recoveryLeafColumn (f 2))} ∈ Q.edges
  simpa using he

/-- Lemma 3.4: the row-majority map is an actual homomorphism `X → Q`. -/
def majorityRecoveryHom (hQ : Q.LocallyAdmissible 12) (h : Hom (X.prod fourEdgeB) Q) :
    Hom X Q where
  toFun v := recoveryMajority (fun j => h (v, recoveryLeafColumn j))
  map_edge := by
    intro e he
    obtain ⟨x, hx⟩ := recovery_enumerate_edge he
    have hxe : Finset.univ.image x ∈ X.edges := hx ▸ he
    have hm := recovery_table_majority_edge hQ
      (h.recovery_table_heads hxe) (h.recovery_table_leaves hxe)
    have him : Finset.univ.image (fun i => recoveryMajority (fun j =>
        h (x i, recoveryLeafColumn j))) =
        e.image (fun v => recoveryMajority (fun j => h (v, recoveryLeafColumn j))) := by
      rw [← hx, Finset.image_image]
      rfl
    exact him ▸ hm

@[simp] theorem majorityRecoveryHom_apply (hQ : Q.LocallyAdmissible 12)
    (h : Hom (X.prod fourEdgeB) Q) (v : V) :
    majorityRecoveryHom hQ h v = recoveryMajority (fun j => h (v, recoveryLeafColumn j)) := rfl

/-- At every nonisolated vertex, the recovered value occurs in two distinct
leaf columns.  This is the compatibility needed when restoring the cone apex. -/
theorem majorityRecoveryHom_leaf_witness (hQ : Q.LocallyAdmissible 12)
    (h : Hom (X.prod fourEdgeB) Q) {v : V} (hv : ∃ e ∈ X.edges, v ∈ e) :
    ∃ j k : Fin 3, j ≠ k ∧
      h (v, recoveryLeafColumn j) = majorityRecoveryHom hQ h v ∧
      h (v, recoveryLeafColumn k) = majorityRecoveryHom hQ h v := by
  obtain ⟨e, he, hv⟩ := hv
  obtain ⟨x, hx⟩ := recovery_enumerate_edge he
  have hxe : Finset.univ.image x ∈ X.edges := hx ▸ he
  rw [← hx] at hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact recoveryMajority_witness (recovery_row_repeats hQ.1 (h.recovery_table_heads hxe) i)

theorem hom_of_product_fourEdgeB (hQ : Q.LocallyAdmissible 12)
    (h : Nonempty (Hom (X.prod fourEdgeB) Q)) : Nonempty (Hom X Q) := by
  obtain ⟨f⟩ := h
  exact ⟨majorityRecoveryHom hQ f⟩

/-- Repeated leaf values in two rows of an edge cannot coincide under a
product homomorphism. This is used to restore an apex after majority recovery. -/
theorem Hom.recovery_repeated_values_ne (h : Hom (X.prod fourEdgeB) Q)
    {a u v : V} (he : {a, u, v} ∈ X.edges) {p q : W}
    (hp : ∃ j : Fin 3, h (u, recoveryLeafColumn j) = p)
    (hq : ∃ k l : Fin 3, k ≠ l ∧ h (v, recoveryLeafColumn k) = q ∧
      h (v, recoveryLeafColumn l) = q) : p ≠ q := by
  obtain ⟨j, hj⟩ := hp
  obtain ⟨k, l, hkl, hk, hl⟩ := hq
  have hchoose : ∃ t : Fin 3, j ≠ t ∧ h (v, recoveryLeafColumn t) = q := by
    by_cases hjk : j = k
    · exact ⟨l, hjk ▸ hkl, hl⟩
    · exact ⟨k, hjk, hk⟩
  obtain ⟨t, hjt, ht⟩ := hchoose
  obtain ⟨s, hsj, hst⟩ := Fin.exists_ne_and_ne_of_two_lt j t (by norm_num : 2 < 3)
  have hB := recovery_B_leaf_edge_distinct s j t ⟨hsj, hst, hjt⟩
  have hpedge := triple_mem_prod he hB
  intro hpq
  have hval : h (u, recoveryLeafColumn j) = h (v, recoveryLeafColumn t) :=
    hj.trans (hpq.trans ht.symm)
  have huv := h.injOn_edge hpedge (by simp) (by simp) hval
  exact (triple_edge_distinct he).2.2 (congrArg Prod.fst huv)

end ActualProduct

end SingleSpectrum.RGraph
