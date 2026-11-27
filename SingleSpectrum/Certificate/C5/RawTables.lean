/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Init

/-! # Pure lookup data for the C5 certificate

These definitions use only Lean's core natural numbers, integers, finite
indices and arrays. Data modules can therefore elaborate and export their
tables before importing the finite-sum or real-analysis proof layers.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate

universe u

/-- A finite lookup tree. Every branch compares the index with a fixed cut;
the certificate generator balances the tree, while its entries are verified
by the exact finite identities that consume the table. -/
inductive LookupTree (α : Type u) where
  | leaf : α → LookupTree α
  | node : Nat → LookupTree α → LookupTree α → LookupTree α

def LookupTree.get {α : Type u} : LookupTree α → Nat → α
  | .leaf a, _ => a
  | .node cut left right, i =>
      if i < cut then left.get i else right.get i

def treeIntEntry {m n : Nat} (a : LookupTree (LookupTree Int))
    (i : Fin m) (j : Fin n) : Int :=
  (a.get i.val).get j.val

def treeFinEntry {m n k : Nat} (a : LookupTree (LookupTree Nat)) (hk : 0 < k)
    (i : Fin m) (j : Fin n) : Fin k :=
  ⟨(a.get i.val).get j.val % k, Nat.mod_lt _ hk⟩

def intEntry {m n : Nat} (a : Array Int) (i : Fin m) (j : Fin n) : Int :=
  (a[i.val * n + j.val]?).getD 0

def finEntry {m n k : Nat} (a : Array Nat) (hk : 0 < k)
    (i : Fin m) (j : Fin n) : Fin k :=
  ⟨((a[i.val * n + j.val]?).getD 0) % k, Nat.mod_lt _ hk⟩

def intMatrixEntry {m n : Nat} (a : Array (Array Int)) (i : Fin m) (j : Fin n) : Int :=
  (((a[i.val]?).getD #[])[j.val]?).getD 0

def finMatrixEntry {m n k : Nat} (a : Array (Array Nat)) (hk : 0 < k)
    (i : Fin m) (j : Fin n) : Fin k :=
  ⟨((((a[i.val]?).getD #[])[j.val]?).getD 0) % k, Nat.mod_lt _ hk⟩

/-- Fixed-width arithmetic decoding, retained as an exact alternative
representation of the same finite integer data. -/
def packedIntEntry {m n : Nat} (a base offset : Nat) (i : Fin m) (j : Fin n) : Int :=
  ((a / base ^ (i.val * n + j.val) % base : Nat) : Int) - (offset : Int)

def packedFinEntry {m n k : Nat} (a base : Nat) (hk : 0 < k)
    (i : Fin m) (j : Fin n) : Fin k :=
  ⟨(a / base ^ (i.val * n + j.val) % base) % k, Nat.mod_lt _ hk⟩

end SingleSpectrum.C5Certificate
