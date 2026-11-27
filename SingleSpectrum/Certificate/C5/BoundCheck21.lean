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

private theorem checked_bound_0 : CertifiedBound (representative 672) := by
  have hrep : representative 672 = BitVec.ofNat 20 77647 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 673) := by
  have hrep : representative 673 = BitVec.ofNat 20 77659 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_2 : CertifiedBound (representative 674) := by
  have hrep : representative 674 = BitVec.ofNat 20 77660 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_3 : CertifiedBound (representative 675) := by
  have hrep : representative 675 = BitVec.ofNat 20 78030 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_4 : CertifiedBound (representative 676) := by
  have hrep : representative 676 = BitVec.ofNat 20 78031 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_5 : CertifiedBound (representative 677) := by
  have hrep : representative 677 = BitVec.ofNat 20 78044 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_6 : CertifiedBound (representative 678) := by
  have hrep : representative 678 = BitVec.ofNat 20 78046 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_7 : CertifiedBound (representative 679) := by
  have hrep : representative 679 = BitVec.ofNat 20 78078 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_8 : CertifiedBound (representative 680) := by
  have hrep : representative 680 = BitVec.ofNat 20 78117 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_9 : CertifiedBound (representative 681) := by
  have hrep : representative 681 = BitVec.ofNat 20 78121 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_10 : CertifiedBound (representative 682) := by
  have hrep : representative 682 = BitVec.ofNat 20 78125 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_11 : CertifiedBound (representative 683) := by
  have hrep : representative 683 = BitVec.ofNat 20 78134 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_12 : CertifiedBound (representative 684) := by
  have hrep : representative 684 = BitVec.ofNat 20 78137 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_13 : CertifiedBound (representative 685) := by
  have hrep : representative 685 = BitVec.ofNat 20 78140 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_14 : CertifiedBound (representative 686) := by
  have hrep : representative 686 = BitVec.ofNat 20 78142 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_15 : CertifiedBound (representative 687) := by
  have hrep : representative 687 = BitVec.ofNat 20 78157 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_16 : CertifiedBound (representative 688) := by
  have hrep : representative 688 = BitVec.ofNat 20 78158 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_17 : CertifiedBound (representative 689) := by
  have hrep : representative 689 = BitVec.ofNat 20 78159 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_18 : CertifiedBound (representative 690) := by
  have hrep : representative 690 = BitVec.ofNat 20 78172 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_19 : CertifiedBound (representative 691) := by
  have hrep : representative 691 = BitVec.ofNat 20 78174 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_20 : CertifiedBound (representative 692) := by
  have hrep : representative 692 = BitVec.ofNat 20 78189 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_21 : CertifiedBound (representative 693) := by
  have hrep : representative 693 = BitVec.ofNat 20 78190 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_22 : CertifiedBound (representative 694) := by
  have hrep : representative 694 = BitVec.ofNat 20 78206 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_23 : CertifiedBound (representative 695) := by
  have hrep : representative 695 = BitVec.ofNat 20 78245 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_24 : CertifiedBound (representative 696) := by
  have hrep : representative 696 = BitVec.ofNat 20 78246 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_25 : CertifiedBound (representative 697) := by
  have hrep : representative 697 = BitVec.ofNat 20 78249 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_26 : CertifiedBound (representative 698) := by
  have hrep : representative 698 = BitVec.ofNat 20 78253 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_27 : CertifiedBound (representative 699) := by
  have hrep : representative 699 = BitVec.ofNat 20 78254 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_28 : CertifiedBound (representative 700) := by
  have hrep : representative 700 = BitVec.ofNat 20 78262 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_29 : CertifiedBound (representative 701) := by
  have hrep : representative 701 = BitVec.ofNat 20 78265 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_30 : CertifiedBound (representative 702) := by
  have hrep : representative 702 = BitVec.ofNat 20 78268 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_31 : CertifiedBound (representative 703) := by
  have hrep : representative 703 = BitVec.ofNat 20 78270 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_21 : ∀ j : Fin 32,
    CertifiedBound (representative ⟨672 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 672) (by decide +kernel)⟩) := by
  intro j
  fin_cases j
  · exact checked_bound_0
  · exact checked_bound_1
  · exact checked_bound_2
  · exact checked_bound_3
  · exact checked_bound_4
  · exact checked_bound_5
  · exact checked_bound_6
  · exact checked_bound_7
  · exact checked_bound_8
  · exact checked_bound_9
  · exact checked_bound_10
  · exact checked_bound_11
  · exact checked_bound_12
  · exact checked_bound_13
  · exact checked_bound_14
  · exact checked_bound_15
  · exact checked_bound_16
  · exact checked_bound_17
  · exact checked_bound_18
  · exact checked_bound_19
  · exact checked_bound_20
  · exact checked_bound_21
  · exact checked_bound_22
  · exact checked_bound_23
  · exact checked_bound_24
  · exact checked_bound_25
  · exact checked_bound_26
  · exact checked_bound_27
  · exact checked_bound_28
  · exact checked_bound_29
  · exact checked_bound_30
  · exact checked_bound_31

end SingleSpectrum.C5Certificate
