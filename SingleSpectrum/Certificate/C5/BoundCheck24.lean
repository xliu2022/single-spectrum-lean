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

private theorem checked_bound_0 : CertifiedBound (representative 768) := by
  have hrep : representative 768 = BitVec.ofNat 20 79451 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 769) := by
  have hrep : representative 769 = BitVec.ofNat 20 79454 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_2 : CertifiedBound (representative 770) := by
  have hrep : representative 770 = BitVec.ofNat 20 79513 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_3 : CertifiedBound (representative 771) := by
  have hrep : representative 771 = BitVec.ofNat 20 79515 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_4 : CertifiedBound (representative 772) := by
  have hrep : representative 772 = BitVec.ofNat 20 79544 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_5 : CertifiedBound (representative 773) := by
  have hrep : representative 773 = BitVec.ofNat 20 79546 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_6 : CertifiedBound (representative 774) := by
  have hrep : representative 774 = BitVec.ofNat 20 79561 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_7 : CertifiedBound (representative 775) := by
  have hrep : representative 775 = BitVec.ofNat 20 79563 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_8 : CertifiedBound (representative 776) := by
  have hrep : representative 776 = BitVec.ofNat 20 79564 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_9 : CertifiedBound (representative 777) := by
  have hrep : representative 777 = BitVec.ofNat 20 79566 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_10 : CertifiedBound (representative 778) := by
  have hrep : representative 778 = BitVec.ofNat 20 79579 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_11 : CertifiedBound (representative 779) := by
  have hrep : representative 779 = BitVec.ofNat 20 79580 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_12 : CertifiedBound (representative 780) := by
  have hrep : representative 780 = BitVec.ofNat 20 79582 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_13 : CertifiedBound (representative 781) := by
  have hrep : representative 781 = BitVec.ofNat 20 79596 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_14 : CertifiedBound (representative 782) := by
  have hrep : representative 782 = BitVec.ofNat 20 79653 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_15 : CertifiedBound (representative 783) := by
  have hrep : representative 783 = BitVec.ofNat 20 79656 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_16 : CertifiedBound (representative 784) := by
  have hrep : representative 784 = BitVec.ofNat 20 79657 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_17 : CertifiedBound (representative 785) := by
  have hrep : representative 785 = BitVec.ofNat 20 79658 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_18 : CertifiedBound (representative 786) := by
  have hrep : representative 786 = BitVec.ofNat 20 79660 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_19 : CertifiedBound (representative 787) := by
  have hrep : representative 787 = BitVec.ofNat 20 79661 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_20 : CertifiedBound (representative 788) := by
  have hrep : representative 788 = BitVec.ofNat 20 79689 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_21 : CertifiedBound (representative 789) := by
  have hrep : representative 789 = BitVec.ofNat 20 79692 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_22 : CertifiedBound (representative 790) := by
  have hrep : representative 790 = BitVec.ofNat 20 79693 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_23 : CertifiedBound (representative 791) := by
  have hrep : representative 791 = BitVec.ofNat 20 79724 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_24 : CertifiedBound (representative 792) := by
  have hrep : representative 792 = BitVec.ofNat 20 79725 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_25 : CertifiedBound (representative 793) := by
  have hrep : representative 793 = BitVec.ofNat 20 79753 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_26 : CertifiedBound (representative 794) := by
  have hrep : representative 794 = BitVec.ofNat 20 79755 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_27 : CertifiedBound (representative 795) := by
  have hrep : representative 795 = BitVec.ofNat 20 79784 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_28 : CertifiedBound (representative 796) := by
  have hrep : representative 796 = BitVec.ofNat 20 79786 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_29 : CertifiedBound (representative 797) := by
  have hrep : representative 797 = BitVec.ofNat 20 79788 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_30 : CertifiedBound (representative 798) := by
  have hrep : representative 798 = BitVec.ofNat 20 79817 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_31 : CertifiedBound (representative 799) := by
  have hrep : representative 799 = BitVec.ofNat 20 79820 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_24 : ∀ j : Fin 32,
    CertifiedBound (representative ⟨768 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 768) (by decide +kernel)⟩) := by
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
