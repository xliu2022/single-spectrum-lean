/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.DiscreteTracking

/-!
# A deterministic first-exit argument

The drift estimate is required only while the state is good. A state whose
past was good and whose coordinate errors remain below the threshold must
itself be good. The proved discrete tracking bound then excludes a first
failure. No random-process success assertion is built into the inputs.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

theorem finite_system_no_first_exit {I : Type*} [Fintype I] [Nonempty I]
    (good : ℕ → Prop) (f noise drift : ℕ → I → ℝ)
    {A M b R : ℝ} {T : ℕ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hinitial : ∀ i, |f 0 i| ≤ A)
    (hnoise : ∀ n, n ≤ T → ∀ i, |noise n i| ≤ M)
    (hdecomp : ∀ n, n ≤ T → ∀ i,
      f n i=f 0 i+noise n i+∑ j ∈ Finset.range n, drift j i)
    (hdrift : ∀ j, j < T → good j → ∀ i,
      |drift j i| ≤ b*(finiteErrorMax (f j)+1))
    (hgood : ∀ n, n ≤ T → (∀ j, j < n → good j) →
      (∀ i, |f n i| < R) → good n)
    (hbudget : (A+M+b*(T : ℝ))*Real.exp ((T : ℝ)*b) < R) :
    ∀ n, n ≤ T → good n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    apply hgood n hn (fun j hj => ih j hj (hj.le.trans hn))
    intro i
    have htrack := finite_system_tracking f noise drift hA hM hb hinitial
      (fun m hm => hnoise m (hm.trans hn))
      (fun m hm => hdecomp m (hm.trans hn))
      (fun j hj => hdrift j (hj.trans_le hn) (ih j hj (hj.le.trans hn))) n le_rfl i
    have hn' : (n : ℝ) ≤ T := by exact_mod_cast hn
    have hfactor : A+M+b*(n : ℝ) ≤ A+M+b*(T : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hn' hb]
    have hexp : Real.exp ((n : ℝ)*b) ≤ Real.exp ((T : ℝ)*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn' hb)
    have hproduct : (A+M+b*(n : ℝ))*Real.exp ((n : ℝ)*b) ≤
        (A+M+b*(T : ℝ))*Real.exp ((T : ℝ)*b) :=
      mul_le_mul hfactor hexp (Real.exp_pos _).le (by positivity)
    exact htrack.trans_lt (hproduct.trans_lt hbudget)

end SingleSpectrum
