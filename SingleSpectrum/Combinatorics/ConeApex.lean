/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.TwoRoots
public import SingleSpectrum.Combinatorics.CliqueProduct
public import SingleSpectrum.Hypergraph.Product
public import SingleSpectrum.Hypergraph.Cone

/-!
# The apex fiber of a homomorphism from a categorical product

This module proves Lemma 3.3 for the actual categorical product and cone.
The three-leaf product is handled by the already proved permutation-clique
form of the Greenwell--Lovász rigidity theorem.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

section Cone

variable {U W : Type*} [DecidableEq U] [DecidableEq W] [Fintype W]

/-- A map into a cone must hit the apex if the source cannot map to the base. -/
theorem Hom.exists_apex_of_noHom_base {F : RGraph 3 U} {Q : RGraph 3 W}
    (f : Hom F Q.cone) (hQ : ¬ Nonempty (Hom F Q)) : ∃ v, f v = none := by
  classical
  by_contra h
  push Not at h
  choose g hg using fun v => Option.ne_none_iff_exists.mp (h v)
  apply hQ
  refine ⟨{ toFun := g, map_edge := ?_ }⟩
  intro e he
  apply (mem_cone_liftBaseEdge Q (e.image g)).mp
  have heq : liftBaseEdge (e.image g) = e.image f := by
    rw [liftBaseEdge, Finset.image_image]
    apply Finset.image_congr
    intro v _
    exact hg v
  rw [heq]
  exact f.map_edge e he

/-- A rooted copy whose root is in the base has exactly one apex leaf. -/
theorem rootedJ_cone_unique_apex_leaf {Q : RGraph 3 W}
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (f : Hom rootedJ Q.cone)
    (hroot : f 0 ≠ none) : ∃! j : Fin 3, f j.succ = none := by
  obtain ⟨v, hv⟩ := f.exists_apex_of_noHom_base hQ
  rcases Fin.eq_zero_or_eq_succ v with hv0 | ⟨j, rfl⟩
  · exact (hroot (hv0 ▸ hv)).elim
  · refine ⟨j, hv, ?_⟩
    intro k hk
    exact Fin.succ_inj.mp (rootedJ_twoCovered.injective f (hk.trans hv.symm))

end Cone

/-- The three edges of `rootedJ` are exactly the triples containing its root. -/
theorem mem_rootedJ_iff (e : Finset (Fin 4)) :
    e ∈ rootedJ.edges ↔ e.card = 3 ∧ 0 ∈ e := by
  revert e
  decide

/-- Permuting the three leaves fixes the root and preserves `rootedJ`. -/
def rootedJLeafPermutation (e : Equiv.Perm (Fin 3)) : Hom rootedJ rootedJ where
  toFun := Fin.cons 0 (fun j => (e j).succ)
  map_edge := by
    intro s hs
    apply (mem_rootedJ_iff _).mpr
    have hinj : Function.Injective (Fin.cons 0 (fun j => (e j).succ)) := by
      apply Fin.cons_injective_of_injective
      · rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero _ hj
      · intro i j hij
        exact e.injective (Fin.succ_inj.mp hij)
    constructor
    · rw [Finset.card_image_of_injective _ hinj]
      exact rootedJ.uniform s hs
    · exact Finset.mem_image.mpr ⟨0, (mem_rootedJ_iff s).mp hs |>.2, by simp⟩

@[simp] theorem rootedJLeafPermutation_zero (e : Equiv.Perm (Fin 3)) :
    rootedJLeafPermutation e 0 = 0 := rfl

@[simp] theorem rootedJLeafPermutation_succ (e : Equiv.Perm (Fin 3)) (j : Fin 3) :
    rootedJLeafPermutation e j.succ = (e j).succ := rfl

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

omit [Nonempty ι] in
/-- Two vertices in a three-uniform edge can be completed to a triple. -/
theorem TwoCovered.exists_triple {A : Type*} [DecidableEq A] {G : RGraph 3 A}
    (hG : G.TwoCovered) {u v : A} (huv : u ≠ v) :
    ∃ w, {u, v, w} ∈ G.edges := by
  obtain ⟨e, he, hu, hv⟩ := hG huv
  have hv' : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hc : ((e.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, G.uniform e he]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  refine ⟨w, ?_⟩
  have heq : e = {u, v, w} := by
    calc
      e = insert u (e.erase u) := (Finset.insert_erase hu).symm
      _ = insert u (insert v ((e.erase u).erase v)) := by rw [Finset.insert_erase hv']
      _ = {u, v, w} := by rw [hw]
  exact heq ▸ he

/-- Coordinate triples determine a triple of the categorical product. -/
theorem coneApex_triple_mem_pi (H : ∀ i, RGraph 3 (V i)) {x y z : ∀ i, V i}
    (he : ∀ i, {x i, y i, z i} ∈ (H i).edges) : {x, y, z} ∈ (pi H).edges := by
  classical
  apply mem_pi.mpr
  have himage (i : ι) : ({x, y, z} : Finset (∀ i, V i)).image (fun w => w i) =
      {x i, y i, z i} := by simp
  constructor
  · let i : ι := Classical.choice inferInstance
    have hc : 3 ≤ ({x, y, z} : Finset (∀ i, V i)).card := by
      calc
        3 = (({x, y, z} : Finset (∀ i, V i)).image (fun w => w i)).card := by
          rw [himage i, (H i).uniform _ (he i)]
        _ ≤ _ := Finset.card_image_le
    exact le_antisymm Finset.card_le_three hc
  · intro i
    rw [himage i]
    exact he i

/-- Two apex preimages agree in some coordinate. -/
theorem cone_apex_preimage_agree {W : Type*} [Fintype W] [DecidableEq W]
    {H : ∀ i, RGraph 3 (V i)} (hH : ∀ i, (H i).TwoCovered)
    {Q : RGraph 3 W} (h : Hom (pi H) Q.cone)
    {x y : ∀ i, V i} (hx : h x = none) (hy : h y = none) :
    ∃ i, x i = y i := by
  classical
  by_contra hxy
  push Not at hxy
  choose z hz using fun i => (hH i).exists_triple (hxy i)
  have he : {x, y, z} ∈ (pi H).edges := coneApex_triple_mem_pi H hz
  have heq : x = y := h.injOn_edge he (by simp) (by simp) (hx.trans hy.symm)
  let i : ι := Classical.choice inferInstance
  exact hxy i (congrFun heq i)

end Product

section FinProduct

variable {m : ℕ} {V : Fin m → Type*}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {H : ∀ i, RGraph 3 (V i)} {Q : RGraph 3 W}

/-- A tuple in the product of the three leaf sets of chosen rooted copies. -/
def rootedJLeafTuple (f : ∀ i, Hom rootedJ (H i)) (x : Fin m → Fin 3) : ∀ i, V i :=
  fun i => f i (x i).succ

variable [Nonempty (Fin m)]

/-- Every coordinatewise permutation clique of the leaf product meets the
apex fiber exactly once. -/
theorem cone_apex_leaf_clique_unique
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (h : Hom (pi H) Q.cone)
    (f : ∀ i, Hom rootedJ (H i)) (hroot : h (fun i => f i 0) ≠ none)
    (e : Fin m → Equiv.Perm (Fin 3)) :
    ∃! j : Fin 3, h (rootedJLeafTuple f (fun i => e i j)) = none := by
  let k : Hom rootedJ Q.cone :=
    h.comp (piLift (fun i => (f i).comp (rootedJLeafPermutation (e i))))
  have hk0 : k 0 = h (fun i => f i 0) := rfl
  have hkj (j : Fin 3) : k j.succ = h (rootedJLeafTuple f (fun i => e i j)) := rfl
  have hkroot : k 0 ≠ none := hk0 ▸ hroot
  simpa only [hkj] using rootedJ_cone_unique_apex_leaf hQ k hkroot

/-- Greenwell--Lovász rigidity on the actual leaf product. -/
theorem cone_apex_leaf_fiber
    (hQ : ¬ Nonempty (Hom rootedJ Q)) (h : Hom (pi H) Q.cone)
    (f : ∀ i, Hom rootedJ (H i)) (hroot : h (fun i => f i 0) ≠ none) :
    ∃ i : Fin m, ∃ a : Fin 3,
      ∀ x : Fin m → Fin 3, h (rootedJLeafTuple f x) = none ↔ x i = a := by
  classical
  let φ : (Fin m → Fin 3) → ℕ := fun x => if h (rootedJLeafTuple f x) = none then 1 else 0
  have h01 (x) : φ x ≤ 1 := by dsimp [φ]; split_ifs <;> omega
  have hsum : PermutationCliqueSumOne φ := by
    intro e
    obtain ⟨j, hj, huniq⟩ := cone_apex_leaf_clique_unique hQ h f hroot e
    have hiff (k : Fin 3) : h (rootedJLeafTuple f (fun i => e i k)) = none ↔ k = j :=
      ⟨huniq k, fun hk => hk ▸ hj⟩
    simp only [φ, hiff]
    simp
  obtain ⟨i, a, ha⟩ := clique_sum_one_dictator (by norm_num : 3 ≤ 3) h01 hsum
  refine ⟨i, a, ?_⟩
  intro x
  simpa [φ] using ha x

/-- Once a family of rooted copies has a nonapex root tuple, its leaf-product
fiber forces the same coordinate on every apex preimage. -/
theorem cone_apex_fiber_of_rootedJ_family
    (hH : ∀ i, (H i).TwoCovered) (hQ : ¬ Nonempty (Hom rootedJ Q))
    (h : Hom (pi H) Q.cone) (f : ∀ i, Hom rootedJ (H i))
    (hroot : h (fun i => f i 0) ≠ none) :
    ∃ i : Fin m, ∃ a : V i,
      (∃ x : ∀ i, V i, h x = none) ∧ ∀ x : ∀ i, V i, h x = none → x i = a := by
  classical
  obtain ⟨i, c, hfiber⟩ := cone_apex_leaf_fiber hQ h f hroot
  refine ⟨i, f i c.succ, ?_, ?_⟩
  · exact ⟨rootedJLeafTuple f (fun _ => c), (hfiber (fun _ => c)).mpr rfl⟩
  · intro z hz
    by_contra hzi
    have havoid (j : Fin m) : ∃ b : Fin 3, f j b.succ ≠ z j := by
      by_cases h0 : f j (0 : Fin 3).succ = z j
      · refine ⟨1, ?_⟩
        intro h1
        have he := rootedJ_twoCovered.injective (f j) (h0.trans h1.symm)
        have : (0 : Fin 3) = 1 := Fin.succ_inj.mp he
        exact (by decide : (0 : Fin 3) ≠ 1) this
      · exact ⟨0, h0⟩
    choose b hb using havoid
    let x : Fin m → Fin 3 := Function.update b i c
    have hxi : x i = c := by simp [x]
    have hx : h (rootedJLeafTuple f x) = none := (hfiber x).mpr hxi
    have hne (j : Fin m) : rootedJLeafTuple f x j ≠ z j := by
      by_cases hji : j = i
      · subst j
        simpa [rootedJLeafTuple, x] using (Ne.symm hzi)
      · simpa [rootedJLeafTuple, x, hji] using hb j
    obtain ⟨j, hj⟩ := cone_apex_preimage_agree hH h hx hz
    exact hne j hj

/-- Two distinct root choices in every factor ensure that one of the two root
tuples lies outside the apex fiber. -/
theorem cone_exists_rootedJ_family_nonapex
    (hH : ∀ i, (H i).TwoCovered) (hlarge : ∀ i, 4 / 9 < (H i).lagrangian)
    (h : Hom (pi H) Q.cone) :
    ∃ f : ∀ i, Hom rootedJ (H i), h (fun i => f i 0) ≠ none := by
  classical
  choose f g hfg using fun i => exists_rootedJ_homs_distinct_roots (hlarge i)
  by_cases hf : h (fun i => f i 0) = none
  · refine ⟨g, ?_⟩
    intro hg
    obtain ⟨i, hi⟩ := cone_apex_preimage_agree hH h hf hg
    exact hfg i hi
  · exact ⟨f, hf⟩

end FinProduct

/-- Lemma 3.3: the nonempty apex fiber is contained in one coordinate fiber.
All objects here are the actual finite hypergraphs, product, and cone. -/
theorem cone_apex_fiber_rigidity
    {m : ℕ} (hm : 2 ≤ m) {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {W : Type*} [Fintype W] [DecidableEq W]
    {H : ∀ i, RGraph 3 (V i)} (hH : ∀ i, (H i).TwoCovered)
    (hlarge : ∀ i, 4 / 9 < (H i).lagrangian)
    {Q : RGraph 3 W} (hQ : ¬ Nonempty (Hom rootedJ Q))
    (h : Hom (pi H) Q.cone) :
    ∃ i : Fin m, ∃ a : V i,
      (∃ x : ∀ i, V i, h x = none) ∧ ∀ x : ∀ i, V i, h x = none → x i = a := by
  let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨f, hf⟩ := cone_exists_rootedJ_family_nonapex hH hlarge h
  exact cone_apex_fiber_of_rootedJ_family hH hQ h f hf

end SingleSpectrum.RGraph
