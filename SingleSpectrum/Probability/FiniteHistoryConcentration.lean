/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteHistorySupport

/-!
# Concentration of centered noise in an actual finite history

Bounds on the conditional kernels are required only for positive-weight
transitions. The history construction then supplies the centered recursion
and preservation of every past noise value automatically.
-/

@[expose] public section

namespace SingleSpectrum.FiniteHistory

open scoped BigOperators

variable {S : Type*} [Fintype S] {T : ℕ} (μ : FiniteLaw S)
  (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S)

theorem noise_mgf (F : S → ℝ) (p : ℕ → ℝ) {B θ : ℝ}
    (hB : 0 ≤ B) (hp0 : ∀ n, 0 ≤ p n) (hθ : |θ| * (2*B) ≤ 1)
    (hjump : ∀ j : Fin T, ∀ h : Fin (j.val+1) → S, ∀ a,
      (κ j h).weight a ≠ 0 → |F a-F (h (Fin.last j.val))| ≤ B)
    (hrare : ∀ j : Fin T, ∀ h : Fin (j.val+1) → S,
      (κ j h).event (fun a => F a-F (h (Fin.last j.val)) ≠ 0) ≤ p j.val)
    (n : ℕ) :
    ((chain μ κ).law n).expect (fun ω => Real.exp (θ*noise κ F n ω)) ≤
      Real.exp (θ^2*(B^2*∑ j ∈ Finset.range n, p j)) := by
  apply (chain μ κ).centered_rare_mgf_on_support (noise κ F) (rawIncrement F) p hB hθ
    (noise_zero κ F) (noise_rec μ κ F)
  · intro j ω ω' hω
    by_cases hj : j < T
    · obtain ⟨a,ha,rfl⟩ := step_support μ κ hj ω ω' hω
      simpa only [rawIncrement,dite_eq_left hj,Function.update_self,historyPrefix,
        Fin.val_last] using hjump ⟨j,hj⟩ (historyPrefix ω j hj.le) a ha
    · simpa only [rawIncrement,dite_eq_right hj,abs_zero] using hB
  · intro j ω
    by_cases hj : j < T
    · change ((if h : j < T then
        (κ ⟨j,h⟩ (historyPrefix ω j h.le)).map
          (fun a => Function.update ω ⟨j+1,by omega⟩ a)
        else FiniteLaw.pointMass ω)).event _ ≤ _
      rw [dite_eq_left hj,FiniteLaw.map_event]
      simpa only [rawIncrement,dite_eq_left hj,Function.update_self,historyPrefix,
        Fin.val_last] using hrare ⟨j,hj⟩ (historyPrefix ω j hj.le)
    · simpa only [rawIncrement,dite_eq_right hj,ne_eq,not_true_eq_false,
        FiniteLaw.event_false] using hp0 j

theorem noise_abs_tail (F : S → ℝ) (p : ℕ → ℝ) {B θ a : ℝ}
    (hB : 0 ≤ B) (hp0 : ∀ n, 0 ≤ p n) (hθ0 : 0 ≤ θ) (hθ : |θ| * (2*B) ≤ 1)
    (hjump : ∀ j : Fin T, ∀ h : Fin (j.val+1) → S, ∀ a,
      (κ j h).weight a ≠ 0 → |F a-F (h (Fin.last j.val))| ≤ B)
    (hrare : ∀ j : Fin T, ∀ h : Fin (j.val+1) → S,
      (κ j h).event (fun a => F a-F (h (Fin.last j.val)) ≠ 0) ≤ p j.val)
    (n : ℕ) :
    ((chain μ κ).law n).event (fun ω => a ≤ |noise κ F n ω|) ≤
      2*Real.exp (-θ*a+θ^2*(B^2*∑ j ∈ Finset.range n, p j)) := by
  let ν := (chain μ κ).law n
  have hplus := noise_mgf μ κ F p hB hp0 hθ hjump hrare n
  have hminus := noise_mgf μ κ F p hB hp0
    (θ := -θ) (by simpa only [abs_neg] using hθ) hjump hrare n
  have hp : ν.event (fun ω => a ≤ noise κ F n ω) ≤
      Real.exp (-θ*a+θ^2*(B^2*∑ j ∈ Finset.range n, p j)) := by
    calc
      _ ≤ Real.exp (-θ*a)*ν.expect (fun ω => Real.exp (θ*noise κ F n ω)) :=
        ν.event_ge_le_exp_mul_expect _ hθ0
      _ ≤ Real.exp (-θ*a)*Real.exp (θ^2*(B^2*∑ j ∈ Finset.range n, p j)) :=
        mul_le_mul_of_nonneg_left hplus (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hn : ν.event (fun ω => a ≤ -noise κ F n ω) ≤
      Real.exp (-θ*a+θ^2*(B^2*∑ j ∈ Finset.range n, p j)) := by
    have hm : ν.expect (fun ω => Real.exp (θ*(-noise κ F n ω))) ≤
        Real.exp (θ^2*(B^2*∑ j ∈ Finset.range n, p j)) := by
      simpa only [neg_sq,mul_neg,neg_mul] using hminus
    calc
      _ ≤ Real.exp (-θ*a)*ν.expect (fun ω => Real.exp (θ*(-noise κ F n ω))) :=
        ν.event_ge_le_exp_mul_expect _ hθ0
      _ ≤ Real.exp (-θ*a)*Real.exp (θ^2*(B^2*∑ j ∈ Finset.range n, p j)) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  exact (ν.event_abs_ge_le _ _).trans (by linarith)

/-- A simultaneous tail bound for all observables and all recorded times.
The probability is taken on the one final history space. -/
theorem noise_union_bound {I : Type*} [Fintype I] (F : I → S → ℝ)
    {B p θ a : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hθ0 : 0 ≤ θ) (hθ : |θ| * (2*B) ≤ 1)
    (hjump : ∀ i, ∀ j : Fin T, ∀ h : Fin (j.val+1) → S, ∀ s,
      (κ j h).weight s ≠ 0 → |F i s-F i (h (Fin.last j.val))| ≤ B)
    (hrare : ∀ i, ∀ j : Fin T, ∀ h : Fin (j.val+1) → S,
      (κ j h).event (fun s => F i s-F i (h (Fin.last j.val)) ≠ 0) ≤ p) :
    ((chain μ κ).law T).event (fun ω => ∃ i : I, ∃ t : Fin (T+1),
      a ≤ |noise κ (F i) t.val ω|) ≤
      (Fintype.card I : ℝ)*((T : ℝ)+1)*2*Real.exp (-θ*a+θ^2*(B^2*((T : ℝ)*p))) := by
  classical
  let ν := (chain μ κ).law T
  have hcover : ν.event (fun ω => ∃ i : I, ∃ t : Fin (T+1),
      a ≤ |noise κ (F i) t.val ω|) ≤
      ∑ z : I × Fin (T+1), ν.event (fun ω => a ≤ |noise κ (F z.1) z.2.val ω|) := by
    apply (ν.event_mono (fun ω h => ?_)).trans (ν.event_exists_le_sum Finset.univ _)
    obtain ⟨i,t,h⟩ := h
    exact ⟨(i,t),Finset.mem_univ _,h⟩
  calc
    _ ≤ ∑ z : I × Fin (T+1), ν.event (fun ω => a ≤ |noise κ (F z.1) z.2.val ω|) := hcover
    _ ≤ ∑ _z : I × Fin (T+1), 2*Real.exp (-θ*a+θ^2*(B^2*((T : ℝ)*p))) := by
      apply Finset.sum_le_sum
      intro z _
      rw [noise_event_final μ κ (F z.1) (by omega) (fun x => a ≤ |x|)]
      apply (noise_abs_tail μ κ (F z.1) (fun _ => p) hB (fun _ => hp)
        hθ0 hθ (hjump z.1) (hrare z.1) z.2.val).trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg θ)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hp
      exact_mod_cast (show z.2.val ≤ T by omega)
    _ = _ := by simp [mul_assoc,Nat.cast_add,Nat.cast_one]

end SingleSpectrum.FiniteHistory
