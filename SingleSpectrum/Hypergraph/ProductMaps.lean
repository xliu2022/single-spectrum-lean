/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Shadow

/-! # Elementary maps and support properties of categorical products -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {A B C D : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

def prodSwapHom (H : RGraph r A) (K : RGraph r B) : Hom (H.prod K) (K.prod H) :=
  prodLift (prodSnd H K) (prodFst H K)

@[simp] theorem prodSwapHom_apply (H : RGraph r A) (K : RGraph r B) (x : A × B) :
    prodSwapHom H K x = (x.2,x.1) := rfl

def prodMapHom {H : RGraph r A} {K : RGraph r B} {H' : RGraph r C} {K' : RGraph r D}
    (f : Hom H H') (g : Hom K K') : Hom (H.prod K) (H'.prod K') :=
  prodLift (f.comp (prodFst H K)) (g.comp (prodSnd H K))

@[simp] theorem prodMapHom_apply
    {H : RGraph r A} {K : RGraph r B} {H' : RGraph r C} {K' : RGraph r D}
    (f : Hom H H') (g : Hom K K') (x : A × B) : prodMapHom f g x = (f x.1,g x.2) := rfl

theorem NoIsolatedVertices.prod {H : RGraph 3 A} {K : RGraph 3 B}
    (hH : H.NoIsolatedVertices) (hK : K.NoIsolatedVertices) :
    (H.prod K).NoIsolatedVertices := by
  rintro ⟨a,b⟩
  obtain ⟨u,v,he⟩ := hH.exists_triple a
  obtain ⟨x,y,hf⟩ := hK.exists_triple b
  exact ⟨{(a,b),(u,x),(v,y)}, triple_mem_prod he hf, by simp⟩

/-- Insert one distinguished coordinate into the remaining product.  The
vertex map is the standard dependent tuple equivalence `Fin.insertNthEquiv`. -/
def piInsertHom {n : ℕ} {V : Fin (n+1) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (i : Fin (n+1)) :
    Hom ((H i).prod (pi (fun j : Fin n => H (i.succAbove j)))) (pi H) where
  toFun p := i.insertNth p.1 p.2
  map_edge := by
    intro e he
    apply mem_pi.mpr
    constructor
    · calc
        _ = e.card := Finset.card_image_of_injective _ (Fin.insertNthEquiv V i).injective
        _ = r := ((H i).prod (pi (fun j : Fin n => H (i.succAbove j)))).uniform e he
    · refine (Fin.forall_iff_succAbove (P := fun k =>
        (e.image (fun p => i.insertNth p.1 p.2)).image (fun x => x k) ∈ (H k).edges) i).mpr ?_
      constructor
      · simpa only [Finset.image_image, Function.comp_def, Fin.insertNth_apply_same] using
          (mem_prod.mp he).2.1
      · intro j
        simpa only [Finset.image_image, Function.comp_def, Fin.insertNth_apply_succAbove] using
          (mem_pi.mp (mem_prod.mp he).2.2).2 j

@[simp] theorem piInsertHom_apply {n : ℕ} {V : Fin (n+1) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) (i : Fin (n+1))
    (p : V i × (∀ j : Fin n, V (i.succAbove j))) :
    piInsertHom H i p = i.insertNth p.1 p.2 := rfl

end SingleSpectrum.RGraph

namespace SingleSpectrum.RGraph

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- When every factor has an edge, projection maps some product edge onto
each prescribed edge of a factor. -/
theorem piProjection_edge_surjective (H : ∀ i, RGraph r (V i))
    (hedges : ∀ i, (H i).edges.Nonempty) (i : ι) {e : Finset (V i)}
    (he : e ∈ (H i).edges) :
    ∃ E ∈ (pi H).edges, E.image (fun x => x i) = e := by
  classical
  choose a ha using hedges
  let a' : ∀ j, Finset (V j) := Function.update a i e
  have ha' (j : ι) : a' j ∈ (H j).edges := by
    by_cases hji : j = i
    · subst j
      simpa [a'] using he
    · simpa [a',hji] using ha j
  let b : Fin r → ∀ j, V j := fun k j => (edgeEnumeration (ha' j) k).val
  let E : Finset (∀ j, V j) := Finset.univ.image b
  have himage (j : ι) : E.image (fun x => x j) = a' j := by
    ext v
    simp only [E,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,⟨k,rfl⟩,rfl⟩
      exact (edgeEnumeration (ha' j) k).property
    · intro hv
      obtain ⟨k,hk⟩ := (edgeEnumeration (ha' j)).surjective ⟨v,hv⟩
      exact ⟨b k,⟨k,rfl⟩,congrArg Subtype.val hk⟩
  have hb : Function.Injective b := by
    intro k l hkl
    apply (edgeEnumeration (ha' i)).injective
    exact Subtype.ext (congrFun hkl i)
  refine ⟨E,mem_pi.mpr ⟨?_,?_⟩,?_⟩
  · simp only [E,Finset.card_image_of_injective _ hb,Finset.card_univ,Fintype.card_fin]
  · intro j
    rw [himage]
    exact ha' j
  · simpa [a'] using himage i

/-- A legal coloring determined by one coordinate induces a legal coloring
of that factor, provided all other factors have an edge. -/
theorem legal_pi_factor {C : Type*} (H : ∀ i, RGraph r (V i))
    (hedges : ∀ i, (H i).edges.Nonempty) {f : (∀ i, V i) → C}
    (hf : (pi H).LegalColoring f) (i : ι) {g : V i → C}
    (hform : ∀ x, f x = g (x i)) : (H i).LegalColoring g :=
  hf.descend (piProjection H i) hform (fun _ he => piProjection_edge_surjective H hedges i he)

/-- Reindex a dependent product along an equivalence of its coordinates. -/
def piReindexHom {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : ∀ i, RGraph r (V i)) (e : κ ≃ ι) :
    Hom (pi (fun k => H (e k))) (pi H) where
  toFun := Equiv.piCongrLeft V e
  map_edge := by
    intro E hE
    apply mem_pi.mpr
    constructor
    · rw [Finset.card_image_of_injective _ (Equiv.piCongrLeft V e).injective]
      exact (mem_pi.mp hE).1
    · intro i
      obtain ⟨k,rfl⟩ := e.surjective i
      simpa only [Finset.image_image,Function.comp_def,Equiv.piCongrLeft_apply_apply] using
        (mem_pi.mp hE).2 k

@[simp] theorem piReindexHom_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : ∀ i, RGraph r (V i)) (e : κ ≃ ι) (x : ∀ k, V (e k)) :
    piReindexHom H e x = Equiv.piCongrLeft V e x := rfl

end SingleSpectrum.RGraph
