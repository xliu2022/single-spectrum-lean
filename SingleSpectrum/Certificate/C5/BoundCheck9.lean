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

private theorem checked_bound_0 : CertifiedBound (representative 288) := by
  have hrep : representative 288 = BitVec.ofNat 20 3870 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_1 : CertifiedBound (representative 289) := by
  have hrep : representative 289 = BitVec.ofNat 20 3871 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_2 : CertifiedBound (representative 290) := by
  have hrep : representative 290 = BitVec.ofNat 20 3894 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_3 : CertifiedBound (representative 291) := by
  have hrep : representative 291 = BitVec.ofNat 20 3895 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_4 : CertifiedBound (representative 292) := by
  have hrep : representative 292 = BitVec.ofNat 20 3896 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_5 : CertifiedBound (representative 293) := by
  have hrep : representative 293 = BitVec.ofNat 20 3897 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_6 : CertifiedBound (representative 294) := by
  have hrep : representative 294 = BitVec.ofNat 20 3898 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_7 : CertifiedBound (representative 295) := by
  have hrep : representative 295 = BitVec.ofNat 20 3899 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_8 : CertifiedBound (representative 296) := by
  have hrep : representative 296 = BitVec.ofNat 20 3902 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_9 : CertifiedBound (representative 297) := by
  have hrep : representative 297 = BitVec.ofNat 20 3903 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_10 : CertifiedBound (representative 298) := by
  have hrep : representative 298 = BitVec.ofNat 20 3912 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_11 : CertifiedBound (representative 299) := by
  have hrep : representative 299 = BitVec.ofNat 20 3913 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_12 : CertifiedBound (representative 300) := by
  have hrep : representative 300 = BitVec.ofNat 20 3914 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_13 : CertifiedBound (representative 301) := by
  have hrep : representative 301 = BitVec.ofNat 20 3915 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_14 : CertifiedBound (representative 302) := by
  have hrep : representative 302 = BitVec.ofNat 20 3918 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_15 : CertifiedBound (representative 303) := by
  have hrep : representative 303 = BitVec.ofNat 20 3919 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_16 : CertifiedBound (representative 304) := by
  have hrep : representative 304 = BitVec.ofNat 20 3930 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_17 : CertifiedBound (representative 305) := by
  have hrep : representative 305 = BitVec.ofNat 20 3931 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_18 : CertifiedBound (representative 306) := by
  have hrep : representative 306 = BitVec.ofNat 20 3932 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_19 : CertifiedBound (representative 307) := by
  have hrep : representative 307 = BitVec.ofNat 20 3933 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_20 : CertifiedBound (representative 308) := by
  have hrep : representative 308 = BitVec.ofNat 20 3934 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_21 : CertifiedBound (representative 309) := by
  have hrep : representative 309 = BitVec.ofNat 20 3935 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_22 : CertifiedBound (representative 310) := by
  have hrep : representative 310 = BitVec.ofNat 20 3966 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_23 : CertifiedBound (representative 311) := by
  have hrep : representative 311 = BitVec.ofNat 20 3967 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_24 : CertifiedBound (representative 312) := by
  have hrep : representative 312 = BitVec.ofNat 20 3968 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_25 : CertifiedBound (representative 313) := by
  have hrep : representative 313 = BitVec.ofNat 20 3969 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_26 : CertifiedBound (representative 314) := by
  have hrep : representative 314 = BitVec.ofNat 20 3970 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_27 : CertifiedBound (representative 315) := by
  have hrep : representative 315 = BitVec.ofNat 20 3971 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_28 : CertifiedBound (representative 316) := by
  have hrep : representative 316 = BitVec.ofNat 20 3974 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_29 : CertifiedBound (representative 317) := by
  have hrep : representative 317 = BitVec.ofNat 20 3975 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_30 : CertifiedBound (representative 318) := by
  have hrep : representative 318 = BitVec.ofNat 20 3976 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

private theorem checked_bound_31 : CertifiedBound (representative 319) := by
  have hrep : representative 319 = BitVec.ofNat 20 3977 := by
    decide +kernel
  rw [hrep]
  simp only [CertifiedBound, totalScore, codeScore_eq_grouped]
  decide +kernel

theorem representative_bounds_9 : ∀ j : Fin 32,
    CertifiedBound (representative ⟨288 + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 288) (by decide +kernel)⟩) := by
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
