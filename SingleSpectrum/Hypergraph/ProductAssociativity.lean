/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.ProductMaps

/-! # Reassociating finite categorical products -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {A B C : Type*}
  [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

def prodAssocHom (X : RGraph r A) (Y : RGraph r B) (Z : RGraph r C) :
    Hom ((X.prod Y).prod Z) (X.prod (Y.prod Z)) :=
  prodLift ((prodFst X Y).comp (prodFst (X.prod Y) Z))
    (prodLift ((prodSnd X Y).comp (prodFst (X.prod Y) Z)) (prodSnd (X.prod Y) Z))

def prodAssocInvHom (X : RGraph r A) (Y : RGraph r B) (Z : RGraph r C) :
    Hom (X.prod (Y.prod Z)) ((X.prod Y).prod Z) :=
  prodLift (prodLift (prodFst X (Y.prod Z)) ((prodFst Y Z).comp (prodSnd X (Y.prod Z))))
    ((prodSnd Y Z).comp (prodSnd X (Y.prod Z)))

@[simp] theorem prodAssocHom_apply (X : RGraph r A) (Y : RGraph r B) (Z : RGraph r C)
    (p : (A × B) × C) : prodAssocHom X Y Z p = (p.1.1, p.1.2, p.2) := rfl

@[simp] theorem prodAssocInvHom_apply (X : RGraph r A) (Y : RGraph r B) (Z : RGraph r C)
    (p : A × (B × C)) : prodAssocInvHom X Y Z p = ((p.1, p.2.1), p.2.2) := rfl

/-- A product with one coordinate receives the identity map of its factor. -/
noncomputable def singletonPiHom {V : Fin 1 → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph r (V i)) : Hom (H 0) (pi H) :=
  piLift (fun i => by obtain rfl := Fin.eq_zero i; exact Hom.id _)

end SingleSpectrum.RGraph
