/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.ProductMaps

/-! # Homomorphisms into induced vertex restrictions -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

/-- Restrict a homomorphism's codomain when all its vertex values lie in
the chosen finite set. -/
def Hom.codRestrict {H : RGraph r A} {K : RGraph r B} (f : Hom H K)
    (s : Finset B) (hs : ∀ v, f v ∈ s) : Hom H (K.restrict s) where
  toFun := fun v => ⟨f v, hs v⟩
  map_edge := by
    intro e he
    apply mem_restrict.mpr
    simpa only [Finset.image_image, Function.comp_def] using f.map_mem he

@[simp] theorem Hom.codRestrict_apply {H : RGraph r A} {K : RGraph r B} (f : Hom H K)
    (s : Finset B) (hs : ∀ v, f v ∈ s) (v : A) : (f.codRestrict s hs v).val = f v := rfl

def restrictMonoHom (H : RGraph r A) {s t : Finset A} (hst : s ⊆ t) :
    Hom (H.restrict s) (H.restrict t) :=
  (H.restrictEmbedding s).toHom.codRestrict t (fun v => hst v.property)

/-- Lift an original edge supported on `s` to an actual edge of the induced
restriction, with its vertex image exactly the original edge. -/
theorem exists_restrict_edge {H : RGraph r A} {e s : Finset A}
    (he : e ∈ H.edges) (hsub : e ⊆ s) :
    ∃ a ∈ (H.restrict s).edges, a.image Subtype.val = e := by
  let a := e.subtype (· ∈ s)
  have ha : a.image Subtype.val = e := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_subtype.mp hw
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v, hsub hv⟩, Finset.mem_subtype.mpr hv, rfl⟩
  refine ⟨a, mem_restrict.mpr ?_, ha⟩
  rwa [ha]

variable [Fintype A] [Fintype B]

/-- Include a product with a restricted first factor into any vertex
restriction containing that Cartesian set of vertices. -/
def prodRestrictLeftIntoHom (X : RGraph r A) (Y : RGraph r B)
    (s : Finset A) (t : Finset (A × B))
    (hst : ∀ a : s, ∀ b : B, (a.val, b) ∈ t) :
    Hom ((X.restrict s).prod Y) ((X.prod Y).restrict t) :=
  (prodMapHom (X.restrictEmbedding s).toHom (Hom.id Y)).codRestrict t
    (fun p => hst p.1 p.2)

/-- The analogous inclusion with a restricted second factor. -/
def prodRestrictRightIntoHom (X : RGraph r A) (Y : RGraph r B)
    (s : Finset B) (t : Finset (A × B))
    (hst : ∀ a : A, ∀ b : s, (a, b.val) ∈ t) :
    Hom (X.prod (Y.restrict s)) ((X.prod Y).restrict t) :=
  (prodMapHom (Hom.id X) (Y.restrictEmbedding s).toHom).codRestrict t
    (fun p => hst p.1 p.2)

end SingleSpectrum.RGraph
