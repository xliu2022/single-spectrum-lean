/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawTables

/-! # Concrete integer tables for C5 certificate block 0

This data module uses only the elementary lookup layer. Rows are separate
constants so no large table expression is elaborated together with Mathlib.
The exact identities involving these tables are checked in `Block0`.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block0

private def factorData_row0 : LookupTree Int :=
  (.node 1 (.leaf (-60)) (.leaf 74))

def factorData : LookupTree (LookupTree Int) :=
  (.leaf factorData_row0)

private def gramData_row0 : LookupTree Int :=
  (.node 1 (.leaf 3600) (.leaf (-4440)))

private def gramData_row1 : LookupTree Int :=
  (.node 1 (.leaf (-4440)) (.leaf 5476))

def gramData : LookupTree (LookupTree Int) :=
  (.node 1 (.leaf gramData_row0) (.leaf gramData_row1))

private def actionData_row0 : LookupTree Nat :=
  (.node 1 (.leaf 0) (.leaf 1))

def actionData : LookupTree (LookupTree Nat) :=
  (.leaf actionData_row0)

private def matrixData_row0 : LookupTree Int :=
  (.node 1 (.leaf 86400) (.leaf (-106560)))

private def matrixData_row1 : LookupTree Int :=
  (.node 1 (.leaf (-106560)) (.leaf 131424))

def matrixData : LookupTree (LookupTree Int) :=
  (.node 1 (.leaf matrixData_row0) (.leaf matrixData_row1))

def factor (t : Fin 1) (i : Fin 2) : Int := treeIntEntry factorData t i

def gram (i j : Fin 2) : Int := treeIntEntry gramData i j

def action (a : Fin 1) (i : Fin 2) : Fin 2 :=
  treeFinEntry actionData (by decide +kernel) a i

def matrix (i j : Fin 2) : Int := treeIntEntry matrixData i j

end SingleSpectrum.C5Certificate.Block0
