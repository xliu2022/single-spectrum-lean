/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.RecoveryPattern

/-! # Local admissibility excludes the majority obstruction -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [DecidableEq V]

theorem recoveryTableEdges_supported (a b m n : Fin 3 → V) (S : Finset V)
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (hm : ∀ i, m i ∈ S) (hn : ∀ i, n i ∈ S) :
    ∀ e ∈ recoveryTableEdges a b m n, e ⊆ S := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    apply Finset.insert_subset_iff.mpr
    refine ⟨hn i, ?_⟩
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hm j
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    change {a p.1, b p.2.1, if p.2.2.2 then n p.2.2.1 else m p.2.2.1} ⊆ S
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    refine ⟨ha _, hb _, ?_⟩
    split_ifs
    · exact hn _
    · exact hm _

theorem recoveryTableEdges_in_graph {Q : RGraph 3 V} {a b m n : Fin 3 → V}
    (hbase : ∀ i, recoveryBaseEdge m n i ∈ Q.edges)
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Bool,
      {a i, b j, if t then n k else m k} ∈ Q.edges) :
    recoveryTableEdges a b m n ⊆ Q.edges := by
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hbase i
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact hhead p.1 p.2.1 p.2.2.1 (Finset.mem_filter.mp hp).2 p.2.2.2

theorem recoveryLeafSet_card_lower {m n : Fin 3 → V} (hm : Function.Injective m) :
    3 ≤ (recoveryLeafSet m n).card := by
  calc
    3 = (Finset.univ.image m).card := by simp [Finset.card_image_of_injective _ hm]
    _ ≤ _ := Finset.card_le_card Finset.subset_union_left

/-- A head value differs from every leaf value in another row. -/
theorem recovery_head_ne_other_leaf {Q : RGraph 3 V} {a b m n : Fin 3 → V}
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Bool,
      {a i, b j, if t then n k else m k} ∈ Q.edges)
    {i k : Fin 3} (hik : i ≠ k) (t : Bool) :
    a i ≠ (if t then n k else m k) ∧ b i ≠ (if t then n k else m k) := by
  obtain ⟨j, hji, hjk⟩ := Fin.exists_ne_and_ne_of_two_lt i k (by norm_num : 2 < 3)
  exact ⟨(triple_edge_distinct (hhead i j k ⟨hji.symm, hik, hjk⟩ t)).2.1,
    (triple_edge_distinct (hhead j i k ⟨hji, hjk, hik⟩ t)).2.2⟩

theorem recovery_old_head_own {m n : Fin 3 → V} {v : V} {i : Fin 3}
    (hv : v ∈ recoveryLeafSet m n)
    (hother : ∀ j, i ≠ j → v ≠ m j ∧ v ≠ n j) :
    v = m i ∨ v = n i := by
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    by_cases hij : i = j
    · exact Or.inl (by simpa [hij] using hj.symm)
    · exact ((hother j hij).1 hj.symm).elim
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
    by_cases hij : i = j
    · exact Or.inr (by simpa [hij] using hj.symm)
    · exact ((hother j hij).2 hj.symm).elim

/-- If every head is an old leaf value and the majority triple is absent,
the three minority values must be distinct. -/
theorem recovery_old_heads_minority_injective {Q : RGraph 3 V} {a b m n : Fin 3 → V}
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Bool,
      {a i, b j, if t then n k else m k} ∈ Q.edges)
    (ha : ∀ i, a i = m i ∨ a i = n i) (hb : ∀ i, b i = m i ∨ b i = n i)
    (hmissing : Finset.univ.image m ∉ Q.edges) : Function.Injective n := by
  intro i j hij
  by_contra hne
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by norm_num : 2 < 3)
  have hai : a i = m i := by
    rcases ha i with h | h
    · exact h
    · have hn := (recovery_head_ne_other_leaf hhead hne true).1
      simp only [↓reduceIte] at hn
      exact (hn (h.trans hij)).elim
  have hbj : b j = m j := by
    rcases hb j with h | h
    · exact h
    · have hn := (recovery_head_ne_other_leaf hhead (Ne.symm hne) true).2
      simp only [↓reduceIte] at hn
      exact (hn (h.trans hij.symm)).elim
  have he := hhead i j k ⟨hne, hki.symm, hkj.symm⟩ false
  have hrange : Finset.univ.image m = {m i, m j, m k} := by
    rw [← recovery_rows_univ ⟨hne, hki.symm, hkj.symm⟩]
    simp
  apply hmissing
  rw [hrange]
  simpa [hai, hbj] using he

/-- The old-head case of the local contradiction, using the 64-case certificate. -/
theorem recovery_old_heads_obstruction {Q : RGraph 3 V} (hQ : Q.LocallyAdmissible 12)
    {a b m n : Fin 3 → V} (hm : Function.Injective m) (hn : Function.Injective n)
    (hnm : ∀ i j, n i ≠ m j)
    (ha : ∀ i, a i = m i ∨ a i = n i) (hb : ∀ i, b i = m i ∨ b i = n i)
    (hE : recoveryTableEdges a b m n ⊆ Q.edges)
    (hmissing : Finset.univ.image m ∉ Q.edges) : False := by
  let f : Fin 3 × Bool → V := fun p => if p.2 then n p.1 else m p.1
  have hf : Function.Injective f := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    cases u <;> cases v
    · exact Prod.ext (hm h) rfl
    · exact (hnm j i h.symm).elim
    · exact (hnm i j h).elim
    · exact Prod.ext (hn h) rfl
  have hma (i) : ∃ t : Bool, f (i, t) = a i := by
    rcases ha i with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  have hmb (i) : ∃ t : Bool, f (i, t) = b i := by
    rcases hb i with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose α hα using hma
  choose β hβ using hmb
  let T := recoveryTableEdges (fun i => (i, α i)) (fun i => (i, β i))
    (fun i => (i, false)) (fun i => (i, true))
  have hfm (i : Fin 3) : f (i, false) = m i := rfl
  have hfn (i : Fin 3) : f (i, true) = n i := rfl
  have hmap : recoveryTableEdges a b m n = T.image (fun e => e.image f) := by
    simpa only [Function.comp_def, hα, hβ, hfm, hfn] using
      recoveryTableEdges_map f (fun i => (i, α i)) (fun i => (i, β i))
        (fun i => (i, false)) (fun i => (i, true))
  have hs : ∀ e ∈ recoveryTableEdges a b m n, e ⊆ recoveryLeafSet m n := by
    apply recoveryTableEdges_supported
    · intro i
      rcases ha i with h | h <;> simp [h]
    · intro i
      rcases hb i with h | h <;> simp [h]
    · exact recovery_m_mem_leaf m n
    · exact recovery_n_mem_leaf m n
  rcases recovery_old_heads_certificate α β with h | h
  · have him : (Finset.univ.image (fun i : Fin 3 => (i, false))).image f =
        Finset.univ.image m := by rw [Finset.image_image]; rfl
    have he := Finset.mem_image.mpr ⟨_, h, him⟩
    rw [← hmap] at he
    exact hmissing (hE he)
  · have hc : (recoveryTableEdges a b m n).card = T.card := by
      rw [hmap, Finset.card_image_of_injective _ (Finset.image_injective hf)]
    have hsub : recoveryTableEdges a b m n ⊆ (Q.induce (recoveryLeafSet m n)).edges :=
      fun e he => mem_induce.mpr ⟨hE he, hs e he⟩
    have hlo := Finset.card_le_card hsub
    have hhi := hQ.2 (recoveryLeafSet m n)
      (by have := recoveryLeafSet_card_lower (n := n) hm; omega)
      ((recoveryLeafSet_card_le m n).trans (by omega))
    have hsize := recoveryLeafSet_card_le m n
    change 5 ≤ T.card at h
    omega

/-- The normalized `(m,m,n)` obstruction cannot occur in a 12-locally
admissible triple system. -/
theorem recovery_pattern_forces_majority {Q : RGraph 3 V} (hQ : Q.LocallyAdmissible 12)
    {a b m n : Fin 3 → V} (hm : Function.Injective m) (hnm : ∀ i j, n i ≠ m j)
    (hbase : ∀ i, recoveryBaseEdge m n i ∈ Q.edges)
    (hhead : ∀ i j k, RecoveryRowsDistinct i j k → ∀ t : Bool,
      {a i, b j, if t then n k else m k} ∈ Q.edges) :
    Finset.univ.image m ∈ Q.edges := by
  classical
  by_contra hmissing
  let L := recoveryLeafSet m n
  let A := (Finset.univ.image a ∪ Finset.univ.image b) \ L
  let S := L ∪ A
  let E := (recoveryHeadEdges a b m n).filter (fun e => ¬ e ⊆ L)
  have hTable := recoveryTableEdges_in_graph hbase hhead
  have haS (i : Fin 3) : a i ∈ S := by
    by_cases h : a i ∈ L
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), h⟩)
  have hbS (i : Fin 3) : b i ∈ S := by
    by_cases h : b i ∈ L
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), h⟩)
  have hsupport : ∀ e ∈ recoveryTableEdges a b m n, e ⊆ S :=
    recoveryTableEdges_supported a b m n S haS hbS
      (fun i => Finset.mem_union_left _ (recovery_m_mem_leaf m n i))
      (fun i => Finset.mem_union_left _ (recovery_n_mem_leaf m n i))
  have hEsub : E ⊆ Q.edges := by
    intro e he
    exact hTable (Finset.mem_union_right _ (Finset.mem_filter.mp he).1)
  have hLcard : L.card ≤ 6 := recoveryLeafSet_card_le m n
  have hLA : Disjoint L A := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvA
    exact (Finset.mem_sdiff.mp hvA).2 hvL
  have hScard : S.card = L.card + A.card := Finset.card_union_of_disjoint hLA
  have hAcard : A.card ≤ 6 := by
    exact (Finset.card_le_card Finset.sdiff_subset).trans (recoveryLeafSet_card_le a b)
  have hSlarge : 2 ≤ S.card := by
    have hlo := recoveryLeafSet_card_lower (n := n) hm
    change 3 ≤ L.card at hlo
    omega
  have hSsmall : S.card ≤ 12 := by omega
  have hQScard := hQ.2 S hSlarge hSsmall
  by_cases hAempty : A = ∅
  · have haL (i : Fin 3) : a i ∈ L := by
      have hs := haS i
      simpa only [S, hAempty, Finset.union_empty] using hs
    have hbL (i : Fin 3) : b i ∈ L := by
      have hs := hbS i
      simpa only [S, hAempty, Finset.union_empty] using hs
    have hao (i : Fin 3) : a i = m i ∨ a i = n i := by
      apply recovery_old_head_own (haL i)
      intro j hij
      exact ⟨(recovery_head_ne_other_leaf hhead hij false).1,
        (recovery_head_ne_other_leaf hhead hij true).1⟩
    have hbo (i : Fin 3) : b i = m i ∨ b i = n i := by
      apply recovery_old_head_own (hbL i)
      intro j hij
      exact ⟨(recovery_head_ne_other_leaf hhead hij false).2,
        (recovery_head_ne_other_leaf hhead hij true).2⟩
    exact recovery_old_heads_obstruction hQ hm
      (recovery_old_heads_minority_injective hhead hao hbo hmissing) hnm hao hbo hTable hmissing
  · have hAnonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    have hdisj : Disjoint (recoveryBaseEdges m n) E := by
      apply Finset.disjoint_left.mpr
      intro e he hE
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hE).2 (recoveryBaseEdge_subset_leaf m n i)
    have hsub : recoveryBaseEdges m n ∪ E ⊆ (Q.induce S).edges := by
      intro e he
      have ht : e ∈ recoveryTableEdges a b m n := by
        rcases Finset.mem_union.mp he with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
      exact mem_induce.mpr ⟨hTable ht, hsupport e ht⟩
    have htotal := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, recoveryBaseEdges_card hm hnm] at htotal
    have hsmall : E.card ≤ A.card + 1 := by omega
    have hget {v : V} (hv : v ∈ A) {e : Finset V}
        (he : e ∈ recoveryHeadEdges a b m n) (hve : v ∈ e) : e ∈ E := by
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      intro hs
      exact (Finset.mem_sdiff.mp hv).2 (hs hve)
    have hdegree (v : V) (hv : v ∈ A) : 3 ≤ (E.filter (fun e => v ∈ e)).card := by
      have hvhead := (Finset.mem_sdiff.mp hv).1
      rcases Finset.mem_union.mp hvhead with hvhead | hvhead
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvhead
        obtain ⟨j, k, hd⟩ := recovery_other_rows i
        have hd' : RecoveryRowsDistinct i k j := ⟨hd.2.1, hd.1, hd.2.2.symm⟩
        have h1 : {a i, b j, m k} ∈ E := hget hv (recoveryHeadEdge_mem a b m n hd false) (by simp)
        have h2 : {a i, b j, n k} ∈ E := hget hv (recoveryHeadEdge_mem a b m n hd true) (by simp)
        have h3 : {a i, b k, m j} ∈ E := hget hv (recoveryHeadEdge_mem a b m n hd' false) (by simp)
        have h4 : {a i, b k, n j} ∈ E := hget hv (recoveryHeadEdge_mem a b m n hd' true) (by simp)
        exact recovery_new_head_degree hQ.1 hEsub h1 h2 h3 h4
          (hnm k k).symm (hnm j j).symm
          (fun h => hd.2.2 (hm h).symm) (hnm j k).symm
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvhead
        obtain ⟨j, k, hd⟩ := recovery_other_rows i
        have hd1 : RecoveryRowsDistinct j i k := ⟨hd.1.symm, hd.2.2, hd.2.1⟩
        have hd2 : RecoveryRowsDistinct k i j := ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩
        have h1 : {b i, a j, m k} ∈ E := by
          apply hget hv _ (by simp)
          simpa [Finset.insert_comm] using recoveryHeadEdge_mem a b m n hd1 false
        have h2 : {b i, a j, n k} ∈ E := by
          apply hget hv _ (by simp)
          simpa [Finset.insert_comm] using recoveryHeadEdge_mem a b m n hd1 true
        have h3 : {b i, a k, m j} ∈ E := by
          apply hget hv _ (by simp)
          simpa [Finset.insert_comm] using recoveryHeadEdge_mem a b m n hd2 false
        have h4 : {b i, a k, n j} ∈ E := by
          apply hget hv _ (by simp)
          simpa [Finset.insert_comm] using recoveryHeadEdge_mem a b m n hd2 true
        exact recovery_new_head_degree hQ.1 hEsub h1 h2 h3 h4
          (hnm k k).symm (hnm j j).symm
          (fun h => hd.2.2 (hm h).symm) (hnm j k).symm
    have hedge (e : Finset V) (he : e ∈ E) : (A.filter (fun v => v ∈ e)).card ≤ 2 := by
      obtain ⟨p, hp, hpE⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      let v := if p.2.2.2 then n p.2.2.1 else m p.2.2.1
      have hvL : v ∈ L := by
        dsimp [v]
        split_ifs
        · exact recovery_n_mem_leaf m n _
        · exact recovery_m_mem_leaf m n _
      have hve : v ∈ e := by rw [← hpE]; simp [recoveryHeadEdge, v]
      have hsub : A.filter (fun w => w ∈ e) ⊆ e.erase v := by
        intro w hw
        obtain ⟨hwA, hwe⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_erase.mpr ⟨?_, hwe⟩
        intro h
        subst w
        exact (Finset.mem_sdiff.mp hwA).2 hvL
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hve, Q.uniform e (hEsub he)] at hc
      exact hc
    exact recovery_incidence_obstruction hQ.1 hAnonempty hEsub hdegree hedge hsmall

end SingleSpectrum.RGraph
