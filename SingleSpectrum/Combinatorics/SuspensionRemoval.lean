/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.SuspensionAnchors
public import SingleSpectrum.Lagrangian.UniformShadow
public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # Removing suspension anchors from a product homomorphism

This module proves the actual finite-hypergraph construction underlying
Lemma 7.2. Isolated vertices are retained throughout the construction.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {A B C D : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]
  [DecidableEq D] [Fintype A] [Fintype B] {k : ℕ}

/-- The second-factor vertices whose chosen column entry is a base vertex. -/
def suspensionBaseVertices (h : A × B → C ⊕ Fin k) (u₀ : A) : Finset B :=
  Finset.univ.filter (fun v => (h (u₀, v)).isLeft)

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] in
@[simp] theorem mem_suspensionBaseVertices (h : A × B → C ⊕ Fin k) (u₀ : A) (v : B) :
    v ∈ suspensionBaseVertices h u₀ ↔ (h (u₀, v)).isLeft := by
  simp [suspensionBaseVertices]

/-- Keep base vertices distinct and identify the vertices bearing each anchor. -/
def suspensionLabel (h : A × B → C ⊕ Fin k) (u₀ : A) (v : B) :
    suspensionBaseVertices h u₀ ⊕ Fin k :=
  match hz : h (u₀, v) with
  | Sum.inl _ => Sum.inl ⟨v, by simp [suspensionBaseVertices, hz]⟩
  | Sum.inr j => Sum.inr j

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] in
@[simp] theorem suspensionLabel_base (h : A × B → C ⊕ Fin k) (u₀ : A)
    (v : suspensionBaseVertices h u₀) :
    suspensionLabel h u₀ v.val = Sum.inl v := by
  have hv := (mem_suspensionBaseVertices h u₀ v.val).mp v.property
  unfold suspensionLabel
  split <;> simp_all

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] in
@[simp] theorem suspensionLabel_eq_inr_iff (h : A × B → C ⊕ Fin k) (u₀ : A)
    (v : B) (j : Fin k) :
    suspensionLabel h u₀ v = Sum.inr j ↔ h (u₀, v) = Sum.inr j := by
  unfold suspensionLabel
  split <;> simp_all

omit [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A] in
@[simp] theorem suspensionLabel_eq_inl_iff (h : A × B → C ⊕ Fin k) (u₀ : A)
    (v : B) (w : suspensionBaseVertices h u₀) :
    suspensionLabel h u₀ v = Sum.inl w ↔ v = w.val := by
  constructor
  · intro hh
    unfold suspensionLabel at hh
    split at hh
    · exact congrArg Subtype.val (Sum.inl.inj hh)
    · contradiction
  · rintro rfl
    exact suspensionLabel_base h u₀ w

/-- The base part of an edge, with the retained vertex type. -/
def suspensionTrace (h : A × B → C ⊕ Fin k) (u₀ : A) (e : Finset B) :
    Finset (suspensionBaseVertices h u₀) := e.subtype (· ∈ suspensionBaseVertices h u₀)

omit [DecidableEq A] [DecidableEq C] [Fintype A] in
@[simp] theorem mem_suspensionTrace (h : A × B → C ⊕ Fin k) (u₀ : A)
    (e : Finset B) (v : suspensionBaseVertices h u₀) :
    v ∈ suspensionTrace h u₀ e ↔ v.val ∈ e := Finset.mem_subtype

theorem exists_prod_edge_projections {r : ℕ} {X : RGraph r A} {Y : RGraph r B}
    {e : Finset A} {f : Finset B} (he : e ∈ X.edges) (hf : f ∈ Y.edges) :
    ∃ E ∈ (X.prod Y).edges, E.image Prod.fst = e ∧ E.image Prod.snd = f := by
  let σ : e ≃ f := e.equivOfCardEq (by rw [X.uniform e he, Y.uniform f hf])
  exact ⟨Finset.univ.image (fun a : e => (a.val, (σ a).val)), matching_edge_prod he hf σ,
    matching_edge_fst e f σ, matching_edge_snd e f σ⟩

theorem suspensionLabel_injOn_edge {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A)
    {f : Finset B} (hf : f ∈ Y.edges) :
    Set.InjOn (suspensionLabel h u₀) (f : Set B) := by
  obtain ⟨e, he⟩ := X.edges_nonempty_of_lagrangian_pos (by linarith)
  obtain ⟨E, hE, _, hEs⟩ := exists_prod_edge_projections he hf
  intro v hv w hw hvw
  cases hz : suspensionLabel h u₀ v with
  | inl v' =>
    have hv' := (suspensionLabel_eq_inl_iff h u₀ v v').mp hz
    have hw' := (suspensionLabel_eq_inl_iff h u₀ w v').mp (hvw.symm.trans hz)
    exact hv'.trans hw'.symm
  | inr j =>
    have hvj := (suspensionLabel_eq_inr_iff h u₀ v j).mp hz
    have hwj := (suspensionLabel_eq_inr_iff h u₀ w j).mp (hvw.symm.trans hz)
    obtain ⟨p, hp, hpv⟩ := Finset.mem_image.mp (hEs.symm ▸ hv)
    obtain ⟨q, hq, hqw⟩ := Finset.mem_image.mp (hEs.symm ▸ hw)
    have hhp : h p = Sum.inr j := by
      have hh := suspension_anchor_column_constant hX hlag h j ⟨f, hf, hv⟩ hvj p.1
      simpa only [← hpv] using hh
    have hhq : h q = Sum.inr j := by
      have hh := suspension_anchor_column_constant hX hlag h j ⟨f, hf, hw⟩ hwj q.1
      simpa only [← hqw] using hh
    have hpq := h.injOn_edge hE hp hq (hhp.trans hhq.symm)
    exact hpv.symm.trans ((congrArg Prod.snd hpq).trans hqw)

theorem suspensionLabel_edge_anchor {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A)
    {f : Finset B} (hf : f ∈ Y.edges) (j : Fin k) :
    Sum.inr j ∈ f.image (suspensionLabel h u₀) := by
  obtain ⟨e, he⟩ := X.edges_nonempty_of_lagrangian_pos (by linarith)
  obtain ⟨E, hE, _, hEs⟩ := exists_prod_edge_projections he hf
  obtain ⟨t, ht, htE⟩ := mem_suspension.mp (h.map_mem hE)
  have hj : Sum.inr j ∈ E.image h := htE ▸ inr_mem_suspensionEdge k t j
  obtain ⟨p, hp, hpj⟩ := Finset.mem_image.mp hj
  have hpf : p.2 ∈ f := hEs ▸ Finset.mem_image_of_mem Prod.snd hp
  have h₀ := suspension_anchor_column_constant hX hlag h j ⟨f, hf, hpf⟩ hpj u₀
  exact Finset.mem_image.mpr ⟨p.2, hpf, (suspensionLabel_eq_inr_iff h u₀ p.2 j).mpr h₀⟩

theorem image_suspensionLabel_edge {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A)
    {f : Finset B} (hf : f ∈ Y.edges) :
    f.image (suspensionLabel h u₀) = suspensionEdge k (suspensionTrace h u₀ f) := by
  ext z
  cases z with
  | inl v => simp
  | inr j => simp [suspensionLabel_edge_anchor hX hlag h u₀ hf j]

theorem card_suspensionTrace_edge {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A)
    {f : Finset B} (hf : f ∈ Y.edges) :
    (suspensionTrace h u₀ f).card = 3 := by
  have hc := congrArg Finset.card (image_suspensionLabel_edge hX hlag h u₀ hf)
  rw [Finset.card_image_of_injOn (suspensionLabel_injOn_edge hX hlag h u₀ hf),
    Y.uniform f hf, card_suspensionEdge] at hc
  omega

/-- The actual triple system obtained by stripping anchor classes. -/
def stripSuspension {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A) :
    RGraph 3 (suspensionBaseVertices h u₀) where
  edges := Y.edges.image (suspensionTrace h u₀)
  uniform := by
    intro p hp
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact card_suspensionTrace_edge hX hlag h u₀ hf

/-- The second factor maps into the suspension of the stripped triple system. -/
def stripSuspensionHom {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A) :
    Hom Y ((stripSuspension hX hlag h u₀).suspension k) where
  toFun := suspensionLabel h u₀
  map_edge := by
    intro f hf
    rw [image_suspensionLabel_edge hX hlag h u₀ hf]
    exact mem_suspension.mpr ⟨_, Finset.mem_image_of_mem _ hf, rfl⟩

/-- Read the base value. The default is used only at isolated bad columns. -/
def suspensionBaseMap (h : A × B → C ⊕ Fin k) (u₀ : A) (c₀ : C)
    (p : A × suspensionBaseVertices h u₀) : C :=
  (h (p.1, p.2.val)).elim (fun c => c) (fun _ => c₀)

theorem suspensionBaseMap_eq {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A) (c₀ : C)
    (u : A) (v : suspensionBaseVertices h u₀) (hv : ∃ f ∈ Y.edges, v.val ∈ f) :
    h (u, v.val) = Sum.inl (suspensionBaseMap h u₀ c₀ (u, v)) := by
  cases hz : h (u, v.val) with
  | inl c => simp [suspensionBaseMap, hz]
  | inr j =>
    have h₀ := suspension_anchor_column_constant hX hlag h j hv hz u₀
    have hv₀ := (mem_suspensionBaseVertices h u₀ v.val).mp v.property
    simp [h₀] at hv₀

/-- Extend a shadow-product triple to a full product edge, and then discard
the anchors in its image. This gives the second homomorphism in Lemma 7.2. -/
def stripSuspensionBaseHom {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A) (c₀ : C) :
    Hom ((X.uniformShadow 3).prod (stripSuspension hX hlag h u₀)) T where
  toFun := suspensionBaseMap h u₀ c₀
  map_edge := by
    intro P hP
    obtain ⟨hPc, hPx, hPy⟩ := mem_prod.mp hP
    obtain ⟨e, he, hPxe, _⟩ := mem_uniformShadow.mp hPx
    obtain ⟨f, hf, hPf⟩ := Finset.mem_image.mp hPy
    let incl : A × suspensionBaseVertices h u₀ → A × B := fun p => (p.1, p.2.val)
    let P₀ := P.image incl
    have hincl : Function.Injective incl := by
      intro p q hpq
      have hfst : p.1 = q.1 := congrArg (fun z : A × B => z.1) hpq
      have hsnd : p.2.val = q.2.val := congrArg (fun z : A × B => z.2) hpq
      exact Prod.ext hfst (Subtype.ext hsnd)
    have hpf (p : A × suspensionBaseVertices h u₀) (hp : p ∈ P) : p.2.val ∈ f := by
      have hh : p.2 ∈ suspensionTrace h u₀ f := hPf.symm ▸ Finset.mem_image_of_mem Prod.snd hp
      exact (mem_suspensionTrace h u₀ f p.2).mp hh
    have hfst : P₀.image Prod.fst ⊆ e := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      exact hPxe (Finset.mem_image_of_mem Prod.fst hp')
    have hsnd : P₀.image Prod.snd ⊆ f := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      exact hpf p' hp'
    have hinjfst : Set.InjOn Prod.fst (P₀ : Set (A × B)) := by
      intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      exact congrArg incl ((prodFst _ _).injOn_edge hP hp' hq' hpq)
    have hinjsnd : Set.InjOn Prod.snd (P₀ : Set (A × B)) := by
      intro p hp q hq hpq
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
      exact congrArg incl ((prodSnd _ _).injOn_edge hP hp' hq' (Subtype.ext hpq))
    obtain ⟨E, hE, hP₀E, _, _⟩ :=
      exists_prod_edge_extending_matching he hf hfst hsnd hinjfst hinjsnd
    obtain ⟨t, ht, htE⟩ := mem_suspension.mp (h.map_mem hE)
    have hbase (p : A × suspensionBaseVertices h u₀) (hp : p ∈ P) :
        h (incl p) = Sum.inl (suspensionBaseMap h u₀ c₀ p) :=
      suspensionBaseMap_eq hX hlag h u₀ c₀ p.1 p.2 ⟨f, hf, hpf p hp⟩
    have hsub : P₀.image h ⊆ t.image Sum.inl := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
      have hh : h (incl p') ∈ suspensionEdge k t :=
        htE.symm ▸ Finset.mem_image_of_mem h (hP₀E (Finset.mem_image_of_mem incl hp'))
      rw [hbase p' hp'] at hh ⊢
      exact Finset.mem_image_of_mem Sum.inl ((inl_mem_suspensionEdge k t _).mp hh)
    have hcard : (P₀.image h).card = 3 := by
      rw [Finset.card_image_of_injOn ((h.injOn_edge hE).mono hP₀E)]
      exact (Finset.card_image_of_injective P hincl).trans hPc
    have heq : P₀.image h = t.image Sum.inl :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, T.uniform t ht, hcard])
    have himg : (P.image (suspensionBaseMap h u₀ c₀)).image Sum.inl = P₀.image h := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr (fun p hp => (hbase p hp).symm)
    have hPt : P.image (suspensionBaseMap h u₀ c₀) = t :=
      Finset.image_injective Sum.inl_injective (himg.trans heq)
    exact hPt ▸ ht

theorem stripSuspension_noHom {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} {F : RGraph 3 D}
    (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (hπ : turanDensity F < X.lagrangian) (hFT : ¬ Nonempty (Hom F T))
    (h : Hom (X.prod Y) (T.suspension k)) (u₀ : A) (c₀ : C) :
    ¬ Nonempty (Hom F (stripSuspension hX hlag h u₀)) := by
  have hex : Nonempty (Hom F (X.uniformShadow 3)) := by
    by_contra hn
    have hb := lagrangian_le_turanDensity_of_noHom hn
    have hs := lagrangian_le_threeShadow X (by omega)
    linarith
  obtain ⟨φ⟩ := hex
  rintro ⟨ψ⟩
  exact hFT ⟨(stripSuspensionBaseHom hX hlag h u₀ c₀).comp (prodLift φ ψ)⟩

/-- Lemma 7.2: a dense two-covered first factor can be removed from a
homomorphism into a suspension, while retaining homomorphism avoidance of
the original forbidden triple system. The witness is an actual triple
system on a finite subset of the second factor's vertices. -/
theorem suspension_product_removal {X : RGraph (k + 3) A} {Y : RGraph (k + 3) B}
    {T : RGraph 3 C} {F : RGraph 3 D}
    (hX : X.TwoCovered) (hlag : 1 / 2 < X.lagrangian)
    (hπ : turanDensity F < X.lagrangian) (hF : F.edges.Nonempty)
    (hFT : ¬ Nonempty (Hom F T)) (h : Hom (X.prod Y) (T.suspension k)) :
    ∃ S : Finset B, ∃ U : RGraph 3 S,
      Nonempty (Hom Y (U.suspension k)) ∧ ¬ Nonempty (Hom F U) := by
  classical
  by_cases hY : Y.edges.Nonempty
  · obtain ⟨e, he⟩ := X.edges_nonempty_of_lagrangian_pos (by linarith)
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by rw [X.uniform e he]; omega)
    obtain ⟨f, hf⟩ := hY
    obtain ⟨E, hE, _, _⟩ := exists_prod_edge_projections he hf
    obtain ⟨t, ht, _⟩ := mem_suspension.mp (h.map_mem hE)
    obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by rw [T.uniform t ht]; omega)
    exact ⟨suspensionBaseVertices h u₀, stripSuspension hX hlag h u₀,
      ⟨stripSuspensionHom hX hlag h u₀⟩,
      stripSuspension_noHom hX hlag hπ hFT h u₀ c₀⟩
  · let S : Finset B := Finset.univ
    let U : RGraph 3 S := empty
    refine ⟨S, U, ?_, ?_⟩
    · refine ⟨⟨fun v => Sum.inl ⟨v, Finset.mem_univ v⟩, ?_⟩⟩
      intro e he
      exact (hY ⟨e, he⟩).elim
    · rintro ⟨φ⟩
      obtain ⟨e, he⟩ := hF
      have hh := φ.map_mem he
      exact Finset.notMem_empty _ hh

end SingleSpectrum.RGraph
