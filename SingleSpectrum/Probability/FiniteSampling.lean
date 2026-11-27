/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteChain
public import Mathlib.Algebra.BigOperators.Field

/-!
# Finite uniform sampling, pushforward, and conditioning

All laws are constructed from their weights. In particular, conditioning
uses the actual positive weight of a finite event and removes outcomes
outside that event from the sample type.
-/

@[expose] public section

namespace SingleSpectrum.FiniteLaw

open scoped BigOperators

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

noncomputable def pointMass (a : Ω) : FiniteLaw Ω := by
  classical
  exact {
    weight := fun b => if b=a then 1 else 0
    nonneg := fun b => by split_ifs <;> norm_num
    total := by simp }

@[simp] theorem pointMass_expect (a : Ω) (X : Ω → ℝ) :
    (pointMass a).expect X=X a := by
  classical
  simp [expect,pointMass]

noncomputable def map (μ : FiniteLaw Ω) (f : Ω → Ω') : FiniteLaw Ω' :=
  μ.evolve (fun a => pointMass (f a))

theorem map_expect (μ : FiniteLaw Ω) (f : Ω → Ω') (X : Ω' → ℝ) :
    (μ.map f).expect X=μ.expect (fun a => X (f a)) := by
  rw [map,μ.evolve_expect]
  simp only [pointMass_expect]

theorem map_event (μ : FiniteLaw Ω) (f : Ω → Ω') (P : Ω' → Prop) :
    (μ.map f).event P=μ.event (fun a => P (f a)) := by
  classical
  rw [← (μ.map f).expect_indicator,μ.map_expect,μ.expect_indicator]

theorem map_weight_ne_zero (μ : FiniteLaw Ω) (f : Ω → Ω') (b : Ω')
    (hb : (μ.map f).weight b ≠ 0) : ∃ a, μ.weight a ≠ 0 ∧ f a=b := by
  classical
  by_contra h
  apply hb
  change (∑ a, μ.weight a*(pointMass (f a)).weight b)=0
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : μ.weight a=0
  · simp only [ha,zero_mul]
  · have hne : b ≠ f a := fun heq => h ⟨a,ha,heq.symm⟩
    simp [pointMass,hne]

def reindex (μ : FiniteLaw Ω) (e : Ω ≃ Ω') : FiniteLaw Ω' where
  weight b := μ.weight (e.symm b)
  nonneg b := μ.nonneg (e.symm b)
  total := by rw [e.symm.sum_comp]; exact μ.total

theorem reindex_event (μ : FiniteLaw Ω) (e : Ω ≃ Ω') (P : Ω' → Prop) :
    (μ.reindex e).event P=μ.event (fun a => P (e a)) := by
  classical
  simpa only [event,reindex,Equiv.apply_symm_apply] using
    e.symm.sum_comp (fun a => if P (e a) then μ.weight a else 0)

variable [DecidableEq Ω]

theorem event_mem (μ : FiniteLaw Ω) (s : Finset Ω) :
    μ.event (fun a => a ∈ s)=∑ a ∈ s, μ.weight a := by
  classical
  calc
    _ = ∑ a, if a ∈ s then μ.weight a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ s <;> simp [ha]
    _ = _ := Finset.sum_ite_mem_eq s μ.weight

noncomputable def uniformOn (s : Finset Ω) (hs : s.Nonempty) : FiniteLaw Ω where
  weight a := if a ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg a := by split_ifs <;> positivity
  total := by
    rw [Finset.sum_ite_mem_eq]
    have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
    simp only [Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc]

theorem uniformOn_expect (s : Finset Ω) (hs : s.Nonempty) (X : Ω → ℝ) :
    (uniformOn s hs).expect X=(∑ a ∈ s, X a)/(s.card : ℝ) := by
  classical
  calc
    _ = ∑ a, if a ∈ s then X a/(s.card : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ s <;> simp [uniformOn,ha,div_eq_mul_inv,mul_comm]
    _ = ∑ a ∈ s, X a/(s.card : ℝ) := Finset.sum_ite_mem_eq _ _
    _ = _ := (Finset.sum_div _ _ _).symm

theorem uniformOn_event (s : Finset Ω) (hs : s.Nonempty) (P : Ω → Prop)
    [DecidablePred P] :
    (uniformOn s hs).event P=((s.filter P).card : ℝ)/(s.card : ℝ) := by
  rw [← (uniformOn s hs).expect_indicator,uniformOn_expect]
  rw [Finset.natCast_card_filter]

/-- Restrict and normalize a positive-weight event. The new sample type
contains only members of the conditioning set. -/
noncomputable def condition (μ : FiniteLaw Ω) (s : Finset Ω)
    (hs : 0 < μ.event (fun a => a ∈ s)) : FiniteLaw s where
  weight a := μ.weight a.val/μ.event (fun a => a ∈ s)
  nonneg a := div_nonneg (μ.nonneg a.val) hs.le
  total := by
    rw [← Finset.sum_div,Finset.sum_coe_sort,← μ.event_mem s]
    exact div_self hs.ne'

theorem condition_event (μ : FiniteLaw Ω) (s : Finset Ω)
    (hs : 0 < μ.event (fun a => a ∈ s)) (P : Ω → Prop) :
    (μ.condition s hs).event (fun a => P a.val)=
      μ.event (fun a => a ∈ s ∧ P a)/μ.event (fun a => a ∈ s) := by
  classical
  have hl : (μ.condition s hs).event (fun a => P a.val)=
      (∑ a ∈ s, if P a then μ.weight a else 0)/μ.event (fun a => a ∈ s) := by
    calc
      _ = ∑ a : s, (if P a.val then μ.weight a.val else 0)/μ.event (fun a => a ∈ s) := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : P a.val <;> simp [condition,ha]
      _ = _ := by
        rw [← Finset.sum_div]
        congr 1
        let F : Ω → ℝ := fun a => if P a then μ.weight a else 0
        calc
          _ = ∑ a : s, F a.val := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : P a.val <;> simp [F,ha]
          _ = ∑ a ∈ s, F a := Finset.sum_coe_sort s F
          _ = _ := rfl
  rw [hl]
  congr 1
  calc
    _ = ∑ a, if a ∈ s then (if P a then μ.weight a else 0) else 0 :=
      (Finset.sum_ite_mem_eq s _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : a ∈ s <;> by_cases hP : P a <;> simp [ha,hP]

theorem condition_event_le (μ : FiniteLaw Ω) (s : Finset Ω)
    (hs : 0 < μ.event (fun a => a ∈ s)) (P : Ω → Prop) :
    (μ.condition s hs).event (fun a => P a.val) ≤
      μ.event P/μ.event (fun a => a ∈ s) := by
  rw [μ.condition_event]
  exact div_le_div_of_nonneg_right (μ.event_mono (fun _ h => h.2)) hs.le

theorem condition_event_le_two_mul (μ : FiniteLaw Ω) (s : Finset Ω)
    (hs : 1/2 ≤ μ.event (fun a => a ∈ s)) (P : Ω → Prop) :
    (μ.condition s (by linarith)).event (fun a => P a.val) ≤ 2*μ.event P := by
  apply (μ.condition_event_le s (by linarith) P).trans
  apply (div_le_iff₀ (by linarith : 0 < μ.event (fun a => a ∈ s))).mpr
  nlinarith [μ.event_nonneg P]

end SingleSpectrum.FiniteLaw
