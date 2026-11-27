/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.GroupedScore
public import SingleSpectrum.Certificate.C5.Representatives
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

private theorem checked_bound_0 : CertifiedBound (representative 832) := by
  have hrep : representative 832 = BitVec.ofNat 20 119631 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 833) := by
  have hrep : representative 833 = BitVec.ofNat 20 131056 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_26 : ∀ j : Fin 2,
    CertifiedBound (representative ⟨832 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 832) (by decide +kernel)⟩) := by
  intro j
  fin_cases j
  · exact checked_bound_0
  · exact checked_bound_1

end SingleSpectrum.C5Certificate
