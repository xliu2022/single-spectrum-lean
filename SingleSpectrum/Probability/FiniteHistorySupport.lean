/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FinitePreservation

/-! # Positive-weight histories consist of actual possible transitions -/

@[expose] public section

namespace SingleSpectrum.FiniteLaw

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

theorem evolve_weight_ne_zero (μ : FiniteLaw Ω) (ν : Ω → FiniteLaw Ω') (b : Ω')
    (hb : (μ.evolve ν).weight b ≠ 0) :
    ∃ a, μ.weight a ≠ 0 ∧ (ν a).weight b ≠ 0 := by
  classical
  by_contra h
  apply hb
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : μ.weight a=0
  · simp only [ha,zero_mul]
  · have hb' : (ν a).weight b=0 := by
      by_contra hn
      exact h ⟨a,ha,hn⟩
    simp only [hb',mul_zero]

theorem pointMass_weight_ne_zero (a b : Ω) (h : (pointMass a).weight b ≠ 0) : b=a := by
  classical
  by_contra hne
  exact h (by simp [pointMass,hne])

end SingleSpectrum.FiniteLaw

namespace SingleSpectrum.FiniteHistory

variable {S : Type*} [Fintype S] {T : ℕ} (μ : FiniteLaw S)
  (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S)

def Compatible (n : ℕ) (ω : FiniteHistory S T) : Prop :=
  μ.weight (ω 0) ≠ 0 ∧ ∀ j : Fin T, j.val < n →
    (κ j (historyPrefix ω j.val j.isLt.le)).weight (ω j.succ) ≠ 0

theorem compatible_of_weight_ne_zero {n : ℕ} (hn : n ≤ T) (ω : FiniteHistory S T)
    (hω : ((chain μ κ).law n).weight ω ≠ 0) : Compatible μ κ n ω := by
  classical
  induction n generalizing ω with
  | zero =>
    obtain ⟨a,ha,rfl⟩ := FiniteLaw.map_weight_ne_zero μ (fun a => fun _ => a) ω hω
    exact ⟨ha,fun j hj => False.elim (by omega)⟩
  | succ n ih =>
    change (((chain μ κ).law n).evolve ((chain μ κ).step n)).weight ω ≠ 0 at hω
    obtain ⟨ω₀,hω₀,hstep⟩ := FiniteLaw.evolve_weight_ne_zero _ _ _ hω
    have hprev := ih (by omega) ω₀ hω₀
    refine ⟨?_,?_⟩
    · rw [step_preserves_past μ κ ω₀ ω hstep 0 (by simp)]
      exact hprev.1
    · intro j hj
      by_cases hjn : j.val < n
      · rw [step_preserves_prefix μ κ hjn.le j.isLt.le ω₀ ω hstep]
        rw [step_preserves_past μ κ ω₀ ω hstep j.succ (by change j.val+1 ≤ n; omega)]
        exact hprev.2 j hjn
      · have hjeq : j.val=n := by omega
        have hnt : n < T := by omega
        have hj' : j=⟨n,hnt⟩ := Fin.ext hjeq
        subst j
        obtain ⟨a,ha,hnext⟩ := step_support μ κ hnt ω₀ ω hstep
        rw [step_preserves_prefix μ κ le_rfl hnt.le ω₀ ω hstep]
        rw [hnext]
        simpa only [Fin.succ_mk,Function.update_self] using ha

/-- Every possible full history obeys an invariant propagated by the
actual conditional kernels. The invariant may depend on the time. -/
theorem Compatible.invariant {n : ℕ} {ω : FiniteHistory S T}
    (hω : Compatible μ κ n ω) (R : ℕ → S → Prop)
    (hinit : ∀ a, μ.weight a ≠ 0 → R 0 a)
    (hstep : ∀ j : Fin T, ∀ h : Fin (j.val+1) → S,
      R j.val (h (Fin.last j.val)) → ∀ a, (κ j h).weight a ≠ 0 → R (j.val+1) a) :
    ∀ i : Fin (T+1), i.val ≤ n → R i.val (ω i) := by
  intro i
  have haux : ∀ k (hkT : k ≤ T), k ≤ n → R k (ω ⟨k,Nat.lt_succ_of_le hkT⟩) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact hinit (ω 0) hω.1
    | succ k ih =>
      intro hkT hkn
      have hk : k < T := by omega
      let j : Fin T := ⟨k,hk⟩
      have hR := ih (by omega) (by omega)
      have hmem := hω.2 j (by change k < n; omega)
      exact hstep j (historyPrefix ω k hk.le) hR (ω j.succ) hmem
  exact haux i.val (by omega)

end SingleSpectrum.FiniteHistory
