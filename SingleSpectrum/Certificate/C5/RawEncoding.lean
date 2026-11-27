/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawBits
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Int.Defs

/-! # Computational six-vertex encodings, independent of hypergraph analysis -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open scoped BigOperators

def triplesFive : Fin 10 → Finset (Fin 5) :=
  ![{0,1,2}, {0,1,3}, {0,1,4}, {0,2,3}, {0,2,4}, {0,3,4}, {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}]

def triplesSix : Fin 20 → Finset (Fin 6) :=
  ![{0,1,2}, {0,1,3}, {0,1,4}, {0,1,5}, {0,2,3}, {0,2,4}, {0,2,5}, {0,3,4}, {0,3,5}, {0,4,5}, {1,2,3}, {1,2,4}, {1,2,5}, {1,3,4}, {1,3,5}, {1,4,5}, {2,3,4}, {2,3,5}, {2,4,5}, {3,4,5}]

def sixIndexTable : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 10, 0, 0, 0, 0, 2, 0, 5, 11, 0, 0, 7, 13, 0, 16, 0, 0, 0, 0, 0, 0, 3, 0, 6, 12, 0, 0, 8, 14, 0, 17, 0, 0, 0, 0, 9, 15, 0, 18, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0]

def indexSix (e : Finset (Fin 6)) : Fin 20 :=
  ⟨((sixIndexTable[(∑ v ∈ e, 2 ^ v.val)]?).getD 0) % 20, Nat.mod_lt _ (by decide +kernel)⟩

theorem indexSix_triples : ∀ i : Fin 20, indexSix (triplesSix i) = i := by decide +kernel

def pullSix (b : BitVec 20) (p : Fin 6 → Fin 6) : BitVec 20 :=
  bitsOfFn (fun i => b.getLsbD (indexSix ((triplesSix i).image p)))

def rootFiveIndices : Fin 10 → Fin 20 :=
  ![0, 1, 2, 4, 5, 7, 10, 11, 13, 16]

def starFiveIndices : Fin 10 → Fin 20 :=
  ![3, 6, 8, 9, 12, 14, 15, 17, 18, 19]

def splitSixIndex : Fin 20 → (Fin 10 ⊕ Fin 10) :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inl 3, Sum.inl 4, Sum.inr 1, Sum.inl 5, Sum.inr 2, Sum.inr 3, Sum.inl 6, Sum.inl 7, Sum.inr 4, Sum.inl 8, Sum.inr 5, Sum.inr 6, Sum.inl 9, Sum.inr 7, Sum.inr 8, Sum.inr 9]

def rootFive (b : BitVec 20) : BitVec 10 :=
  bitsOfFn (fun i => b.getLsbD (rootFiveIndices i))

def starFive (b : BitVec 20) : BitVec 10 :=
  bitsOfFn (fun i => b.getLsbD (starFiveIndices i))

def joinSix (a b : BitVec 10) : BitVec 20 :=
  bitsOfFn (fun i => (splitSixIndex i).elim
    (fun j : Fin 10 => a.getLsbD j) (fun j : Fin 10 => b.getLsbD j))

theorem split_root_index : ∀ i : Fin 10,
    splitSixIndex (rootFiveIndices i) = Sum.inl i := by decide +kernel

theorem split_star_index : ∀ i : Fin 10,
    splitSixIndex (starFiveIndices i) = Sum.inr i := by decide +kernel

theorem merge_split_index : ∀ i : Fin 20,
    (splitSixIndex i).elim rootFiveIndices starFiveIndices = i := by decide +kernel

@[simp] theorem rootFive_joinSix (a b : BitVec 10) : rootFive (joinSix a b) = a := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h (j : Fin 10) : (rootFive (joinSix a b)).getLsbD j = a.getLsbD j := by
    simp only [rootFive, joinSix, getLsbD_bitsOfFn, split_root_index, Sum.elim_inl]
  exact h ⟨i, hi⟩

@[simp] theorem starFive_joinSix (a b : BitVec 10) : starFive (joinSix a b) = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h (j : Fin 10) : (starFive (joinSix a b)).getLsbD j = b.getLsbD j := by
    simp only [starFive, joinSix, getLsbD_bitsOfFn, split_star_index, Sum.elim_inr]
  exact h ⟨i, hi⟩

@[simp] theorem joinSix_root_star (b : BitVec 20) :
    joinSix (rootFive b) (starFive b) = b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h (j : Fin 20) :
      (joinSix (rootFive b) (starFive b)).getLsbD j = b.getLsbD j := by
    simp only [joinSix, getLsbD_bitsOfFn]
    have hm := merge_split_index j
    cases hs : splitSixIndex j with
    | inl k =>
      simp only [hs, Sum.elim_inl] at hm ⊢
      simp only [rootFive, getLsbD_bitsOfFn, hm]
    | inr k =>
      simp only [hs, Sum.elim_inr] at hm ⊢
      simp only [starFive, getLsbD_bitsOfFn, hm]
  exact h ⟨i, hi⟩

theorem triplesSix_rootFive : ∀ i : Fin 10,
    triplesSix (rootFiveIndices i) = (triplesFive i).image Fin.castSucc := by decide +kernel


end SingleSpectrum.C5Certificate
