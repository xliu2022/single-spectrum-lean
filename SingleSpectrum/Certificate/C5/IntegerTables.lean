/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
import SingleSpectrum.Certificate.C5.RawTables
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs

/-! # Integer table interfaces for finite-sum certificate proofs

The numerical lookup definitions are re-exported from `RawTables`.
This compatibility layer adds the notation and finite-sum interfaces
used by the exact matrix identities, without re-elaborating the data.
-/
