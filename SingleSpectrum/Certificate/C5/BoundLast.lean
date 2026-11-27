/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
import SingleSpectrum.Certificate.C5.GroupedScore
import SingleSpectrum.Certificate.C5.Representatives
import Mathlib.Tactic.FinCases

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate

theorem representative_last_bound : CertifiedBound (representative 834) := by
  have hrep : representative 834 = BitVec.ofNat 20 241500 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

end SingleSpectrum.C5Certificate
