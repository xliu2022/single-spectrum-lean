/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.SuspensionRemoval
public import SingleSpectrum.Hypergraph.ProductAssociativity
public import SingleSpectrum.Turan.Classes

/-! # The suspension avoidance class

The class `D_F` from Section 7.1 consists of actual finite hypergraphs mapping
to suspensions of finite triple systems avoiding `F` as a homomorphism. The
factor-removal property is unconditional; the exact supremum assumes only
the density--Lagrangian identity for the one specified forbidden graph.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {W : Type} [DecidableEq W] (F : RGraph 3 W) (k : ℕ)

/-- The class `D_F` of Section 7.1, with `k` suspension anchors. -/
def SuspensionAvoiding {V : Type} [Fintype V] [DecidableEq V]
    (H : RGraph (k + 3) V) : Prop :=
  ∃ n : ℕ, ∃ T : RGraph 3 (Fin n),
    ¬ Nonempty (Hom F T) ∧ Nonempty (Hom H (T.suspension k))

theorem SuspensionAvoiding.inverse_hom {V U : Type}
    [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {H : RGraph (k + 3) V} {K : RGraph (k + 3) U}
    (hK : SuspensionAvoiding F k K) (f : Hom H K) : SuspensionAvoiding F k H := by
  obtain ⟨n, T, hT, ⟨g⟩⟩ := hK
  exact ⟨n, T, hT, ⟨g.comp f⟩⟩

theorem suspensionAvoiding_homClosed : HomClosed (SuspensionAvoiding F k) := by
  intro V U _ _ _ _ H T f hT
  exact hT.inverse_hom F k f

/-- A witness on any finite vertex type can be reindexed to the class's
canonical finite vertex types. -/
theorem suspensionAvoiding_of_hom {V C : Type}
    [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : RGraph (k + 3) V} {T : RGraph 3 C}
    (hT : ¬ Nonempty (Hom F T)) (h : Hom H (T.suspension k)) :
    SuspensionAvoiding F k H := by
  let e := Fintype.equivFin C
  refine ⟨Fintype.card C, T.map e.toEmbedding, ?_, ?_⟩
  · rintro ⟨f⟩
    exact hT ⟨(mapEquivInverse T e).toHom.comp f⟩
  · exact ⟨((T.mapEmbedding e.toEmbedding).toHom.suspension k).comp h⟩

theorem suspension_mem_suspensionAvoiding {C : Type} [Fintype C] [DecidableEq C]
    {T : RGraph 3 C} (hT : ¬ Nonempty (Hom F T)) :
    SuspensionAvoiding F k (T.suspension k) :=
  suspensionAvoiding_of_hom F k hT (Hom.id _)

theorem SuspensionAvoiding.remove_factor {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    (hXY : SuspensionAvoiding F k (X.prod Y))
    (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (hπ : F.turanDensity < X.lagrangian) (hF : F.edges.Nonempty) :
    SuspensionAvoiding F k Y := by
  obtain ⟨n, T, hT, ⟨h⟩⟩ := hXY
  obtain ⟨S, U, ⟨g⟩, hU⟩ := suspension_product_removal hX hlag hπ hF hT h
  exact suspensionAvoiding_of_hom F k hU g

theorem SuspensionAvoiding.lagrangian_le {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : SuspensionAvoiding F k H) :
    H.lagrangian ≤ suspensionFactor k * F.turanDensity := by
  obtain ⟨n, T, hT, ⟨h⟩⟩ := hH
  calc
    H.lagrangian ≤ (T.suspension k).lagrangian := h.lagrangian_le
    _ = suspensionFactor k * T.lagrangian := lagrangian_suspension T k
    _ ≤ suspensionFactor k * F.turanDensity :=
      mul_le_mul_of_nonneg_left (lagrangian_le_turanDensity_of_noHom hT)
        (suspensionFactor_pos k).le

theorem suspensionAvoiding_of_edges_empty {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : H.edges = ∅) (hF : F.edges.Nonempty) :
    SuspensionAvoiding F k H := by
  refine ⟨1, empty, ?_, ?_⟩
  · rintro ⟨f⟩
    obtain ⟨e, he⟩ := hF
    have hh := f.map_mem he
    exact Finset.notMem_empty _ hh
  · refine ⟨⟨fun _ => Sum.inl (0 : Fin 1), ?_⟩⟩
    intro e he
    simp [hH] at he

/-- Adding vertices that lie in no edge preserves the suspension class,
including the case in which the retained vertex set is empty. -/
theorem SuspensionAvoiding.of_restrict {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} {s : Finset V}
    (hH : SuspensionAvoiding F k (H.restrict s))
    (hsupport : ∀ e ∈ H.edges, e ⊆ s) (hF : F.edges.Nonempty) :
    SuspensionAvoiding F k H := by
  by_cases hs : s.Nonempty
  · have heq : H.induce s = H := by
      ext e
      exact ⟨fun he => (mem_induce.mp he).1, fun he => mem_induce.mpr ⟨he, hsupport e he⟩⟩
    have hh := hH.inverse_hom F k (H.induceToRestrict s hs)
    simpa only [heq] using hh
  · apply suspensionAvoiding_of_edges_empty F k _ hF
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hepos : 0 < e.card := by rw [H.uniform e he]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hepos
    exact hs ⟨v, hsupport e he hv⟩

/-- Remove a nonempty finite list of dense two-covered factors while
carrying an arbitrary remaining graph through the induction. -/
theorem SuspensionAvoiding.remove_fin_pi_factors {n : ℕ} {V : Fin (n + 1) → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (k + 3) (V i))
    {U : Type} [Fintype U] [DecidableEq U] {Z : RGraph (k + 3) U}
    (hHZ : SuspensionAvoiding F k ((pi H).prod Z))
    (hcover : ∀ i, (H i).TwoCovered)
    (hlarge : ∀ i, max (1 / 2) F.turanDensity < (H i).lagrangian)
    (hF : F.edges.Nonempty) : SuspensionAvoiding F k Z := by
  induction n with
  | zero =>
    have hXZ := hHZ.inverse_hom F k (prodMapHom (singletonPiHom H) (Hom.id Z))
    exact hXZ.remove_factor F k (hcover 0)
      ((le_max_left _ _).trans_lt (hlarge 0)) ((le_max_right _ _).trans_lt (hlarge 0)) hF
  | succ n ih =>
    let H' := fun j : Fin (n + 1) => H ((0 : Fin (n + 2)).succAbove j)
    have hXZ : SuspensionAvoiding F k ((H 0).prod ((pi H').prod Z)) :=
      hHZ.inverse_hom F k ((prodMapHom (piInsertHom H 0) (Hom.id Z)).comp
        (prodAssocInvHom (H 0) (pi H') Z))
    have htail := hXZ.remove_factor F k (hcover 0)
      ((le_max_left _ _).trans_lt (hlarge 0)) ((le_max_right _ _).trans_lt (hlarge 0)) hF
    exact ih H' htail (fun j => hcover _) (fun j => hlarge _)

theorem SuspensionAvoiding.remove_pi_factors {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (k + 3) (V i))
    {U : Type} [Fintype U] [DecidableEq U] {Z : RGraph (k + 3) U}
    (hHZ : SuspensionAvoiding F k ((pi H).prod Z))
    (hcover : ∀ i, (H i).TwoCovered)
    (hlarge : ∀ i, max (1 / 2) F.turanDensity < (H i).lagrangian)
    (hF : F.edges.Nonempty) : SuspensionAvoiding F k Z := by
  let n := Fintype.card ι - 1
  have hn : Fintype.card ι = n + 1 := by
    dsimp [n]
    exact (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : Fin (n + 1) ≃ ι := (finCongr hn.symm).trans (Fintype.equivFin ι).symm
  have hclass := hHZ.inverse_hom F k (prodMapHom (piReindexHom H e) (Hom.id Z))
  exact hclass.remove_fin_pi_factors F k (fun i => H (e i))
    (fun i => hcover (e i)) (fun i => hlarge (e i)) hF

theorem suspensionAvoiding_lagrangian_mem_values {V : Type} [Fintype V] [DecidableEq V]
    {H : RGraph (k + 3) V} (hH : SuspensionAvoiding F k H) :
    H.lagrangian ∈ ClassLagrangianValues (SuspensionAvoiding F k) := by
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, H.map e.toEmbedding, ?_, ?_⟩
  · exact hH.inverse_hom F k (mapEquivInverse H e).toHom
  · exact le_antisymm (mapEquivInverse H e).toHom.lagrangian_le
      (H.mapEmbedding e.toEmbedding).toHom.lagrangian_le

theorem suspensionAvoiding_values_nonempty (hF : F.edges.Nonempty) :
    (ClassLagrangianValues (SuspensionAvoiding F k)).Nonempty := by
  refine ⟨0, 0, empty, suspensionAvoiding_of_edges_empty F k rfl hF, lagrangian_empty⟩

/-- Equation (7.2), conditional only on the density--Lagrangian identity
for the specified forbidden triple system. -/
theorem suspensionAvoiding_lagrangian_supremum (hF : F.edges.Nonempty)
    (hbridge : F.turanDensity = homAvoidingLagrangianSup F) :
    sSup (ClassLagrangianValues (SuspensionAvoiding F k)) =
      suspensionFactor k * F.turanDensity := by
  apply le_antisymm
  · apply csSup_le (suspensionAvoiding_values_nonempty F k hF)
    rintro x ⟨n, H, hH, rfl⟩
    exact hH.lagrangian_le F k
  · have hbound : homAvoidingLagrangianSup F ≤
        sSup (ClassLagrangianValues (SuspensionAvoiding F k)) / suspensionFactor k := by
      apply csSup_le (homAvoidingLagrangianValues_nonempty hF)
      rintro x ⟨n, T, hT, rfl⟩
      apply (le_div_iff₀ (suspensionFactor_pos k)).mpr
      rw [mul_comm, ← lagrangian_suspension T k]
      exact le_csSup (classLagrangianValues_bddAbove _)
        (suspensionAvoiding_lagrangian_mem_values F k (suspension_mem_suspensionAvoiding F k hT))
    rw [← hbridge] at hbound
    simpa [mul_comm] using (le_div_iff₀ (suspensionFactor_pos k)).mp hbound

end SingleSpectrum
