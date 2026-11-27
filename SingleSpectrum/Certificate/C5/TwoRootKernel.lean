/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.TwoRootGroupingData
public import SingleSpectrum.Certificate.C5.FastKernels
public import SingleSpectrum.Certificate.C5.FastSelectBits
public import Mathlib.Tactic.FinCases

/-! # Exact invariance of the two-root kernel

There are 16 symmetries and 256 Boolean functions on the eight edge roles.
Each symmetry is checked in a separate kernel reduction.
-/

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

def twoRootLeftRole (i : Fin 4) : Fin 8 :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by decide)⟩

def twoRootRightRole (i : Fin 4) : Fin 8 :=
  ⟨i.val + 4, Nat.add_lt_add_right i.isLt 4⟩

def twoRootBooleanKernel (x : Fin 8 → Bool) : ℤ :=
  fastKernel1 (packBits4 (fun i => x (twoRootLeftRole i)))
    (packBits4 (fun i => x (twoRootRightRole i)))

private theorem checked_twoRoot_kernel_0 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (0 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_1 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (1 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_2 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (2 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_3 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (3 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_4 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (4 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_5 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (5 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_6 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (6 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_7 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (7 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_8 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (8 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_9 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (9 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_10 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (10 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_11 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (11 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_12 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (12 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_13 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (13 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_14 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (14 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

private theorem checked_twoRoot_kernel_15 : ∀ x : Fin 8 → Bool,
    twoRootBooleanKernel (fun k => x (twoRootRole (15 : Fin 16) k)) =
      twoRootBooleanKernel x := by
  decide +kernel

theorem twoRootBooleanKernel_invariant (s : Fin 16) (x : Fin 8 → Bool) :
    twoRootBooleanKernel (fun k => x (twoRootRole s k)) = twoRootBooleanKernel x := by
  fin_cases s
  · exact checked_twoRoot_kernel_0 x
  · exact checked_twoRoot_kernel_1 x
  · exact checked_twoRoot_kernel_2 x
  · exact checked_twoRoot_kernel_3 x
  · exact checked_twoRoot_kernel_4 x
  · exact checked_twoRoot_kernel_5 x
  · exact checked_twoRoot_kernel_6 x
  · exact checked_twoRoot_kernel_7 x
  · exact checked_twoRoot_kernel_8 x
  · exact checked_twoRoot_kernel_9 x
  · exact checked_twoRoot_kernel_10 x
  · exact checked_twoRoot_kernel_11 x
  · exact checked_twoRoot_kernel_12 x
  · exact checked_twoRoot_kernel_13 x
  · exact checked_twoRoot_kernel_14 x
  · exact checked_twoRoot_kernel_15 x

end SingleSpectrum.C5Certificate
