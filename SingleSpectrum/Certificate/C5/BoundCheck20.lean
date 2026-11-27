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

private theorem checked_bound_0 : CertifiedBound (representative 640) := by
  have hrep : representative 640 = BitVec.ofNat 20 31205 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 641) := by
  have hrep : representative 641 = BitVec.ofNat 20 31207 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_2 : CertifiedBound (representative 642) := by
  have hrep : representative 642 = BitVec.ofNat 20 31215 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_3 : CertifiedBound (representative 643) := by
  have hrep : representative 643 = BitVec.ofNat 20 31220 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_4 : CertifiedBound (representative 644) := by
  have hrep : representative 644 = BitVec.ofNat 20 31228 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_5 : CertifiedBound (representative 645) := by
  have hrep : representative 645 = BitVec.ofNat 20 31440 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_6 : CertifiedBound (representative 646) := by
  have hrep : representative 646 = BitVec.ofNat 20 31472 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_7 : CertifiedBound (representative 647) := by
  have hrep : representative 647 = BitVec.ofNat 20 31728 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_8 : CertifiedBound (representative 648) := by
  have hrep : representative 648 = BitVec.ofNat 20 32496 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_9 : CertifiedBound (representative 649) := by
  have hrep : representative 649 = BitVec.ofNat 20 32736 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_10 : CertifiedBound (representative 650) := by
  have hrep : representative 650 = BitVec.ofNat 20 32752 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_11 : CertifiedBound (representative 651) := by
  have hrep : representative 651 = BitVec.ofNat 20 65520 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_12 : CertifiedBound (representative 652) := by
  have hrep : representative 652 = BitVec.ofNat 20 76984 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_13 : CertifiedBound (representative 653) := by
  have hrep : representative 653 = BitVec.ofNat 20 77000 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_14 : CertifiedBound (representative 654) := by
  have hrep : representative 654 = BitVec.ofNat 20 77001 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_15 : CertifiedBound (representative 655) := by
  have hrep : representative 655 = BitVec.ofNat 20 77002 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_16 : CertifiedBound (representative 656) := by
  have hrep : representative 656 = BitVec.ofNat 20 77006 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_17 : CertifiedBound (representative 657) := by
  have hrep : representative 657 = BitVec.ofNat 20 77018 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_18 : CertifiedBound (representative 658) := by
  have hrep : representative 658 = BitVec.ofNat 20 77128 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_19 : CertifiedBound (representative 659) := by
  have hrep : representative 659 = BitVec.ofNat 20 77129 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_20 : CertifiedBound (representative 660) := by
  have hrep : representative 660 = BitVec.ofNat 20 77131 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_21 : CertifiedBound (representative 661) := by
  have hrep : representative 661 = BitVec.ofNat 20 77132 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_22 : CertifiedBound (representative 662) := by
  have hrep : representative 662 = BitVec.ofNat 20 77133 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_23 : CertifiedBound (representative 663) := by
  have hrep : representative 663 = BitVec.ofNat 20 77135 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_24 : CertifiedBound (representative 664) := by
  have hrep : representative 664 = BitVec.ofNat 20 77147 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_25 : CertifiedBound (representative 665) := by
  have hrep : representative 665 = BitVec.ofNat 20 77148 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_26 : CertifiedBound (representative 666) := by
  have hrep : representative 666 = BitVec.ofNat 20 77164 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_27 : CertifiedBound (representative 667) := by
  have hrep : representative 667 = BitVec.ofNat 20 77165 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_28 : CertifiedBound (representative 668) := by
  have hrep : representative 668 = BitVec.ofNat 20 77292 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_29 : CertifiedBound (representative 669) := by
  have hrep : representative 669 = BitVec.ofNat 20 77640 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_30 : CertifiedBound (representative 670) := by
  have hrep : representative 670 = BitVec.ofNat 20 77641 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_31 : CertifiedBound (representative 671) := by
  have hrep : representative 671 = BitVec.ofNat 20 77643 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_20 : ∀ j : Fin 32,
    CertifiedBound (representative ⟨640 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 640) (by decide +kernel)⟩) := by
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
