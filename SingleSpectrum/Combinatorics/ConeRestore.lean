/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.ConeRecovery
public import SingleSpectrum.Combinatorics.TwoRoots
public import SingleSpectrum.Hypergraph.SparseIsolates
public import SingleSpectrum.Lagrangian.ConeIsolates

/-! # Restoring the apex after majority recovery

Isolated vertices of the root-deleted source are assigned distinct new base
vertices. This is the final combinatorial step of Theorem 3.1.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {H : RGraph 3 V} {Q : RGraph 3 W}

def coneRecoveryLift (g : Hom (H.prod fourEdgeB) Q.cone) :
    Hom (H.prod fourEdgeB) (Q.addIsolates V).cone :=
  (Q.addIsolatesEmbedding V).cone.toHom.comp g

@[simp] theorem coneRecoveryLift_apply (g : Hom (H.prod fourEdgeB) Q.cone)
    (p : V × Fin 5) : coneRecoveryLift g p = Option.map Sum.inl (g p) := rfl

def coneRecoveryBaseValue (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) (p : V × Fin 5) : W ⊕ V :=
  if hp : p.1 = a then Sum.inr a else
    Sum.inl ((g p).get (Option.isSome_iff_ne_none.mpr (havoid p.1 hp p.2)))

theorem coneRecoveryBaseValue_coherence (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) {p : V × Fin 5} (hp : p.1 ≠ a) :
    coneRecoveryLift g p = some (coneRecoveryBaseValue g a havoid p) := by
  cases hg : g p with
  | none => exact (havoid p.1 hp p.2 hg).elim
  | some w => simp [coneRecoveryBaseValue, hp, hg]

theorem coneRecoveryBaseValue_left (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) {p : V × Fin 5} (hp : p.1 ≠ a) :
    ∃ w : W, coneRecoveryBaseValue g a havoid p = Sum.inl w := by
  unfold coneRecoveryBaseValue
  rw [dite_eq_right hp]
  exact ⟨_, rfl⟩

/-- A base-valued map on the root-deleted product.  The deleted root is an
isolated vertex and is sent to one of the added isolated base vertices. -/
def coneRecoveryBaseHom (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) :
    Hom ((H.deleteVertex a).prod fourEdgeB) (Q.addIsolates V) where
  toFun := coneRecoveryBaseValue g a havoid
  map_edge := by
    intro e he
    obtain ⟨hcard, hfirst, hsecond⟩ := mem_prod.mp he
    have hfirstH := (mem_deleteVertex.mp hfirst).1
    have hfirstA := (mem_deleteVertex.mp hfirst).2
    have heH : e ∈ (H.prod fourEdgeB).edges := mem_prod.mpr ⟨hcard, hfirstH, hsecond⟩
    apply (mem_cone_liftBaseEdge (Q.addIsolates V) _).mp
    have him : liftBaseEdge (e.image (coneRecoveryBaseValue g a havoid)) =
        e.image (coneRecoveryLift g) := by
      rw [liftBaseEdge, Finset.image_image]
      apply Finset.image_congr
      intro p hp
      have hpa : p.1 ≠ a := by
        intro h
        apply hfirstA
        exact Finset.mem_image.mpr ⟨p, hp, h⟩
      exact (coneRecoveryBaseValue_coherence g a havoid hpa).symm
    rw [him]
    exact (coneRecoveryLift g).map_edge e heH

theorem coneRecoveryBaseHom_coherence (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) {v : V} (hv : v ≠ a) (b : Fin 5) :
    coneRecoveryLift g (v, b) = some (coneRecoveryBaseHom g a havoid (v, b)) :=
  coneRecoveryBaseValue_coherence g a havoid hv

/-- An actual homomorphism of one factor into an enlarged cone is recovered
from the product map when only one row can contain apex preimages. -/
theorem exists_cone_hom_of_productB_fiber (hQ : Q.LocallyAdmissible 12)
    (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) :
    Nonempty (Hom H (Q.addIsolates V).cone) := by
  classical
  let f := coneRecoveryBaseHom g a havoid
  let m := majorityRecoveryHom (hQ.addIsolates (W := V)) f
  let active : V → Prop := fun v => ∃ e ∈ (H.deleteVertex a).edges, v ∈ e
  let b : V → W ⊕ V := fun v => if active v then m v else Sum.inr v
  let F : V → Option (W ⊕ V) := fun v => if v = a then none else some (b v)
  have hactive_ne (v : V) (hv : active v) : v ≠ a := by
    intro h
    subst v
    obtain ⟨e, he, hae⟩ := hv
    exact (mem_deleteVertex.mp he).2 hae
  have hactive_left (v : V) (hv : active v) : ∃ w : W, m v = Sum.inl w := by
    obtain ⟨j, _, _, hj, _⟩ := majorityRecoveryHom_leaf_witness
      (hQ.addIsolates (W := V)) f hv
    obtain ⟨w, hw⟩ := coneRecoveryBaseValue_left g a havoid
      (p := (v, recoveryLeafColumn j)) (hactive_ne v hv)
    exact ⟨w, hj.symm.trans hw⟩
  have hactive_witness (v : V) (hv : active v) :
      ∃ j k : Fin 3, j ≠ k ∧
        coneRecoveryLift g (v, recoveryLeafColumn j) = some (m v) ∧
        coneRecoveryLift g (v, recoveryLeafColumn k) = some (m v) := by
    obtain ⟨j, k, hjk, hj, hk⟩ := majorityRecoveryHom_leaf_witness
      (hQ.addIsolates (W := V)) f hv
    refine ⟨j, k, hjk, ?_, ?_⟩
    · exact (coneRecoveryBaseHom_coherence g a havoid (hactive_ne v hv) _).trans
        (congrArg some hj)
    · exact (coneRecoveryBaseHom_coherence g a havoid (hactive_ne v hv) _).trans
        (congrArg some hk)
  have hbase_ne {u v : V} (he : {a, u, v} ∈ H.edges) : b u ≠ b v := by
    by_cases hu : active u
    · by_cases hv : active v
      · obtain ⟨j, _, _, hj, _⟩ := hactive_witness u hu
        obtain ⟨k, l, hkl, hk, hl⟩ := hactive_witness v hv
        have hne := (coneRecoveryLift g).recovery_repeated_values_ne he
          ⟨j, hj⟩ ⟨k, l, hkl, hk, hl⟩
        simpa only [b, ite_eq_left hu, ite_eq_left hv, ne_eq, Option.some.injEq] using hne
      · obtain ⟨w, hw⟩ := hactive_left u hu
        simp [b, hu, hv, hw]
    · by_cases hv : active v
      · obtain ⟨w, hw⟩ := hactive_left v hv
        simp [b, hu, hv, hw]
      · simpa [b, hu, hv] using (triple_edge_distinct he).2.2
  refine ⟨{ toFun := F, map_edge := ?_ }⟩
  intro e he
  by_cases hae : a ∈ e
  · have hc : (e.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hae, H.uniform e he]
    obtain ⟨u, v, huv, huvE⟩ := Finset.card_eq_two.mp hc
    have heq : e = {a, u, v} := by
      calc
        e = insert a (e.erase a) := (Finset.insert_erase hae).symm
        _ = {a, u, v} := by rw [huvE]
    have het : {a, u, v} ∈ H.edges := heq ▸ he
    have hd := triple_edge_distinct het
    have hbuv := hbase_ne het
    have hcone := (mem_cone_apexEdge (Q.addIsolates V) ({b u, b v} : Finset (W ⊕ V))).mpr
      (by simp [hbuv])
    rw [heq]
    simpa [F, hd.1.symm, hd.2.1.symm, apexEdge, liftBaseEdge] using hcone
  · have heD : e ∈ (H.deleteVertex a).edges := mem_deleteVertex.mpr ⟨he, hae⟩
    have him : e.image F = liftBaseEdge (e.image m) := by
      rw [liftBaseEdge, Finset.image_image]
      apply Finset.image_congr
      intro v hv
      have hva : v ≠ a := by intro h; subst v; exact hae hv
      have hav : active v := ⟨e, heD, hv⟩
      simp [F, b, hva, hav]
    rw [him, mem_cone_liftBaseEdge]
    exact m.map_edge e heD

theorem lagrangian_le_of_productB_fiber (hQ : Q.LocallyAdmissible 12)
    (g : Hom (H.prod fourEdgeB) Q.cone) (a : V)
    (havoid : ∀ v, v ≠ a → ∀ b, g (v, b) ≠ none) :
    H.lagrangian ≤ max (4 / 9) Q.cone.lagrangian := by
  obtain ⟨f⟩ := exists_cone_hom_of_productB_fiber hQ g a havoid
  exact f.lagrangian_le.trans (cone_addIsolates_lagrangian_le Q)

end SingleSpectrum.RGraph
