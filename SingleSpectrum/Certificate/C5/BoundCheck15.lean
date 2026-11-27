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

private theorem checked_bound_0 : CertifiedBound (representative 480) := by
  have hrep : representative 480 = BitVec.ofNat 20 12658 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 481) := by
  have hrep : representative 481 = BitVec.ofNat 20 12659 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_2 : CertifiedBound (representative 482) := by
  have hrep : representative 482 = BitVec.ofNat 20 12660 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_3 : CertifiedBound (representative 483) := by
  have hrep : representative 483 = BitVec.ofNat 20 12661 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_4 : CertifiedBound (representative 484) := by
  have hrep : representative 484 = BitVec.ofNat 20 12662 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_5 : CertifiedBound (representative 485) := by
  have hrep : representative 485 = BitVec.ofNat 20 12663 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_6 : CertifiedBound (representative 486) := by
  have hrep : representative 486 = BitVec.ofNat 20 12664 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_7 : CertifiedBound (representative 487) := by
  have hrep : representative 487 = BitVec.ofNat 20 12665 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_8 : CertifiedBound (representative 488) := by
  have hrep : representative 488 = BitVec.ofNat 20 12666 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_9 : CertifiedBound (representative 489) := by
  have hrep : representative 489 = BitVec.ofNat 20 12667 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_10 : CertifiedBound (representative 490) := by
  have hrep : representative 490 = BitVec.ofNat 20 12668 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_11 : CertifiedBound (representative 491) := by
  have hrep : representative 491 = BitVec.ofNat 20 12669 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_12 : CertifiedBound (representative 492) := by
  have hrep : representative 492 = BitVec.ofNat 20 12670 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_13 : CertifiedBound (representative 493) := by
  have hrep : representative 493 = BitVec.ofNat 20 12671 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_14 : CertifiedBound (representative 494) := by
  have hrep : representative 494 = BitVec.ofNat 20 12768 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_15 : CertifiedBound (representative 495) := by
  have hrep : representative 495 = BitVec.ofNat 20 12769 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_16 : CertifiedBound (representative 496) := by
  have hrep : representative 496 = BitVec.ofNat 20 12771 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_17 : CertifiedBound (representative 497) := by
  have hrep : representative 497 = BitVec.ofNat 20 12773 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_18 : CertifiedBound (representative 498) := by
  have hrep : representative 498 = BitVec.ofNat 20 12774 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_19 : CertifiedBound (representative 499) := by
  have hrep : representative 499 = BitVec.ofNat 20 12775 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_20 : CertifiedBound (representative 500) := by
  have hrep : representative 500 = BitVec.ofNat 20 12783 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_21 : CertifiedBound (representative 501) := by
  have hrep : representative 501 = BitVec.ofNat 20 12784 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_22 : CertifiedBound (representative 502) := by
  have hrep : representative 502 = BitVec.ofNat 20 12785 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_23 : CertifiedBound (representative 503) := by
  have hrep : representative 503 = BitVec.ofNat 20 12787 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_24 : CertifiedBound (representative 504) := by
  have hrep : representative 504 = BitVec.ofNat 20 12788 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_25 : CertifiedBound (representative 505) := by
  have hrep : representative 505 = BitVec.ofNat 20 12789 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_26 : CertifiedBound (representative 506) := by
  have hrep : representative 506 = BitVec.ofNat 20 12790 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_27 : CertifiedBound (representative 507) := by
  have hrep : representative 507 = BitVec.ofNat 20 12791 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_28 : CertifiedBound (representative 508) := by
  have hrep : representative 508 = BitVec.ofNat 20 12796 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_29 : CertifiedBound (representative 509) := by
  have hrep : representative 509 = BitVec.ofNat 20 12797 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_30 : CertifiedBound (representative 510) := by
  have hrep : representative 510 = BitVec.ofNat 20 12799 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_31 : CertifiedBound (representative 511) := by
  have hrep : representative 511 = BitVec.ofNat 20 13104 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_15 : ∀ j : Fin 32,
    CertifiedBound (representative ⟨480 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 480) (by decide +kernel)⟩) := by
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
