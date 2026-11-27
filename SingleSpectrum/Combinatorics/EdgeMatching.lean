/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.GeneralColoringExtension
public import Mathlib.Logic.Equiv.Fintype

/-! # Extending partial matchings between uniform edges -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem matching_edge_fst (e : Finset A) (f : Finset B) (σ : e ≃ f) :
    (Finset.univ.image (fun a : e => (a.val, (σ a).val))).image Prod.fst = e := by
  ext a
  simp

theorem matching_edge_snd (e : Finset A) (f : Finset B) (σ : e ≃ f) :
    (Finset.univ.image (fun a : e => (a.val, (σ a).val))).image Prod.snd = f := by
  ext b
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, ⟨a, rfl⟩, rfl⟩
    exact (σ a).property
  · intro hb
    obtain ⟨a, ha⟩ := σ.surjective ⟨b, hb⟩
    exact ⟨(a.val, (σ a).val), ⟨a, rfl⟩, congrArg Subtype.val ha⟩

/-- A partial matching with injective coordinate projections extends to a
bijection of any two equal-size finite sets containing its projections. -/
theorem exists_edgeEquiv_extending_matching {e : Finset A} {f : Finset B}
    (hcard : e.card = f.card) {P : Finset (A × B)}
    (hfst : P.image Prod.fst ⊆ e) (hsnd : P.image Prod.snd ⊆ f)
    (hinjfst : Set.InjOn Prod.fst (P : Set (A × B)))
    (hinjsnd : Set.InjOn Prod.snd (P : Set (A × B))) :
    ∃ σ : e ≃ f, ∀ p ∈ P, ∀ hp : p.1 ∈ e, (σ ⟨p.1, hp⟩).val = p.2 := by
  classical
  let e₀ : e ≃ f := e.equivOfCardEq hcard
  let a : P → f := fun p => e₀ ⟨p.val.1, hfst (Finset.mem_image_of_mem _ p.property)⟩
  let b : P → f := fun p => ⟨p.val.2, hsnd (Finset.mem_image_of_mem _ p.property)⟩
  have ha : Function.Injective a := by
    intro p q hpq
    apply Subtype.ext
    apply hinjfst p.property q.property
    exact congrArg Subtype.val (e₀.injective hpq)
  have hb : Function.Injective b := by
    intro p q hpq
    apply Subtype.ext
    exact hinjsnd p.property q.property (congrArg Subtype.val hpq)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  refine ⟨e₀.trans τ, ?_⟩
  intro p hp hp'
  exact congrArg Subtype.val (hτ ⟨p, hp⟩)

variable [Fintype A] [Fintype B]

/-- Complete a prescribed partial matching to an actual product edge. -/
theorem exists_prod_edge_extending_matching {r : ℕ} {X : RGraph r A} {Y : RGraph r B}
    {e : Finset A} {f : Finset B} (he : e ∈ X.edges) (hf : f ∈ Y.edges)
    {P : Finset (A × B)} (hfst : P.image Prod.fst ⊆ e) (hsnd : P.image Prod.snd ⊆ f)
    (hinjfst : Set.InjOn Prod.fst (P : Set (A × B)))
    (hinjsnd : Set.InjOn Prod.snd (P : Set (A × B))) :
    ∃ E ∈ (X.prod Y).edges, P ⊆ E ∧ E.image Prod.fst = e ∧ E.image Prod.snd = f := by
  obtain ⟨σ, hσ⟩ := exists_edgeEquiv_extending_matching
    (show e.card = f.card by rw [X.uniform e he, Y.uniform f hf]) hfst hsnd hinjfst hinjsnd
  refine ⟨Finset.univ.image (fun a : e => (a.val, (σ a).val)), matching_edge_prod he hf σ,
    ?_, matching_edge_fst e f σ, matching_edge_snd e f σ⟩
  intro p hp
  refine Finset.mem_image.mpr ⟨⟨p.1, hfst (Finset.mem_image_of_mem _ hp)⟩, Finset.mem_univ _, ?_⟩
  exact Prod.ext rfl (hσ p hp _)

end SingleSpectrum.RGraph
