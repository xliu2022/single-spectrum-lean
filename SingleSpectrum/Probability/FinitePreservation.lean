/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteHistory

/-! # Marginals of preserved finite-history observables -/

@[expose] public section

namespace SingleSpectrum.FiniteChain

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (D : FiniteChain Ω)

theorem event_step_eq_of_preserved (P : (n : ℕ) → Ω n → Prop) (n : ℕ)
    (hP : ∀ ω ω', (D.step n ω).weight ω' ≠ 0 → (P (n+1) ω' ↔ P n ω)) :
    (D.law (n+1)).event (P (n+1))=(D.law n).event (P n) := by
  classical
  rw [law,FiniteLaw.evolve_event]
  have hinner (ω : Ω n) : (D.step n ω).event (P (n+1))=if P n ω then (1:ℝ) else 0 := by
    calc
      _ = (D.step n ω).event (fun _ => P n ω) :=
        (D.step n ω).event_congr_of_support (hP ω)
      _ = _ := by by_cases hω : P n ω <;> simp only [hω,ite_true,ite_false,
          FiniteLaw.event_true,FiniteLaw.event_false]
  simp only [hinner,FiniteLaw.expect_indicator]

theorem event_eq_of_preserved (P : (n : ℕ) → Ω n → Prop) {t T : ℕ} (htT : t ≤ T)
    (hP : ∀ n, t ≤ n → n < T → ∀ ω ω',
      (D.step n ω).weight ω' ≠ 0 → (P (n+1) ω' ↔ P n ω)) :
    (D.law T).event (P T)=(D.law t).event (P t) := by
  have haux : ∀ k, t ≤ k → k ≤ T → (D.law k).event (P k)=(D.law t).event (P t) := by
    intro k
    induction k with
    | zero =>
      intro ht _
      have heq : t=0 := by omega
      subst t
      rfl
    | succ k ih =>
      intro ht hk
      by_cases heq : t=k+1
      · subst t
        rfl
      · have htk : t ≤ k := by omega
        rw [D.event_step_eq_of_preserved P k (hP k htk (by omega)),ih htk (by omega)]
  exact haux T htT le_rfl

end SingleSpectrum.FiniteChain

namespace SingleSpectrum.FiniteHistory

variable {S : Type*} [Fintype S] {T : ℕ} (μ : FiniteLaw S)
  (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S)

/-- The final full history has the same law for a past noise value as the
chain had at that time. This is proved from preservation of that prefix. -/
theorem noise_event_final (F : S → ℝ) {t : ℕ} (ht : t ≤ T) (P : ℝ → Prop) :
    ((chain μ κ).law T).event (fun ω => P (noise κ F t ω))=
      ((chain μ κ).law t).event (fun ω => P (noise κ F t ω)) := by
  apply (chain μ κ).event_eq_of_preserved (fun _ ω => P (noise κ F t ω)) ht
  intro n htn _ ω ω' hω
  rw [noise_preserved μ κ htn ω ω' hω F]

end SingleSpectrum.FiniteHistory
