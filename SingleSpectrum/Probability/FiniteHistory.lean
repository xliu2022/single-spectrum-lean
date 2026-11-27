/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Probability.FiniteSampling
public import SingleSpectrum.Probability.RareIncrementSupport

/-!
# A finite history model for adaptive sampling

For a fixed horizon `T`, the state records `T+1` values. At time `n<T` the
kernel sees only the prefix through time `n` and writes the next value;
later coordinates have no influence on that choice. After `T` the chain
is frozen. This makes past observables actual functions on one finite
sample type, while retaining exact conditional finite laws.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

abbrev FiniteHistory (S : Type*) (T : ℕ) := Fin (T+1) → S

def historyPrefix {S : Type*} {T : ℕ} (ω : FiniteHistory S T) (n : ℕ) (hn : n ≤ T) :
    Fin (n+1) → S := fun i => ω ⟨i.val,by omega⟩

namespace FiniteHistory

variable {S : Type*} [Fintype S] {T : ℕ}

noncomputable def chain (μ : FiniteLaw S)
    (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S) :
    FiniteChain (fun _ => FiniteHistory S T) where
  initial := μ.map (fun a => fun _ => a)
  step n ω := if hn : n < T then
    (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).map
      (fun a => Function.update ω ⟨n+1,by omega⟩ a)
    else FiniteLaw.pointMass ω

variable (μ : FiniteLaw S)
  (κ : (n : Fin T) → (Fin (n.val+1) → S) → FiniteLaw S)

theorem step_support {n : ℕ} (hn : n < T) (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) :
    ∃ a, (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).weight a ≠ 0 ∧
      ω'=Function.update ω ⟨n+1,by omega⟩ a := by
  classical
  change ((if h : n < T then
    (κ ⟨n,h⟩ (historyPrefix ω n h.le)).map
      (fun a => Function.update ω ⟨n+1,by omega⟩ a)
    else FiniteLaw.pointMass ω)).weight ω' ≠ 0 at hω
  rw [dite_eq_left hn] at hω
  obtain ⟨a,ha,heq⟩ := FiniteLaw.map_weight_ne_zero _ _ _ hω
  exact ⟨a,ha,heq.symm⟩

theorem step_frozen {n : ℕ} (hn : T ≤ n) (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) : ω'=ω := by
  classical
  by_contra hne
  apply hω
  simp [chain,show ¬ n < T by omega,FiniteLaw.pointMass,hne]

/-- Positive-weight transitions preserve every coordinate already written. -/
theorem step_preserves_past {n : ℕ} (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0)
    (i : Fin (T+1)) (hi : i.val ≤ n) : ω' i=ω i := by
  classical
  by_cases hn : n < T
  · obtain ⟨a,_,rfl⟩ := step_support μ κ hn ω ω' hω
    apply Function.update_of_ne
    intro heq
    have hval := congrArg Fin.val heq
    change i.val=n+1 at hval
    omega
  · rw [step_frozen μ κ (by omega) ω ω' hω]

theorem step_preserves_prefix {n j : ℕ} (hj : j ≤ n) (hjT : j ≤ T)
    (ω ω' : FiniteHistory S T) (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) :
    historyPrefix ω' j hjT=historyPrefix ω j hjT := by
  funext i
  exact step_preserves_past μ κ ω ω' hω ⟨i.val,by omega⟩
    (by change i.val ≤ n; omega)

theorem step_expect_next {n : ℕ} (hn : n < T) (ω : FiniteHistory S T) (F : S → ℝ) :
    ((chain μ κ).step n ω).expect (fun ω' => F (ω' ⟨n+1,by omega⟩))=
      (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).expect F := by
  classical
  change ((if h : n < T then
    (κ ⟨n,h⟩ (historyPrefix ω n h.le)).map
      (fun a => Function.update ω ⟨n+1,by omega⟩ a)
    else FiniteLaw.pointMass ω)).expect _=_
  rw [dite_eq_left hn,FiniteLaw.map_expect]
  simp only [Function.update_self]

def rawIncrement (F : S → ℝ) (n : ℕ) (ω ω' : FiniteHistory S T) : ℝ :=
  if hn : n < T then F (ω' ⟨n+1,by omega⟩)-F (ω ⟨n,by omega⟩) else 0

def noiseTerm (F : S → ℝ) (n : ℕ) (ω : FiniteHistory S T) : ℝ :=
  if hn : n < T then F (ω ⟨n+1,by omega⟩)-
    (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).expect F else 0

def noise (F : S → ℝ) (n : ℕ) (ω : FiniteHistory S T) : ℝ :=
  ∑ j ∈ Finset.range n, noiseTerm κ F j ω

@[simp] theorem noise_zero (F : S → ℝ) (ω : FiniteHistory S T) : noise κ F 0 ω=0 := by
  simp only [noise,Finset.range_zero,Finset.sum_empty]

theorem rawIncrement_expect {n : ℕ} (hn : n < T) (ω : FiniteHistory S T) (F : S → ℝ) :
    ((chain μ κ).step n ω).expect (rawIncrement F n ω)=
      (κ ⟨n,hn⟩ (historyPrefix ω n hn.le)).expect F-F (ω ⟨n,by omega⟩) := by
  have hraw : rawIncrement F n ω =
      (fun ω' => F (ω' ⟨n+1,by omega⟩)-F (ω ⟨n,by omega⟩)) := by
    funext ω'
    simp only [rawIncrement,dite_eq_left hn]
  rw [hraw,FiniteLaw.expect_sub,FiniteLaw.expect_const,step_expect_next μ κ hn ω F]

theorem noiseTerm_preserved {n j : ℕ} (hjn : j < n) (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) (F : S → ℝ) :
    noiseTerm κ F j ω'=noiseTerm κ F j ω := by
  by_cases hj : j < T
  · rw [noiseTerm,dite_eq_left hj,noiseTerm,dite_eq_left hj]
    rw [step_preserves_past μ κ ω ω' hω ⟨j+1,by omega⟩
      (by change j+1 ≤ n; omega)]
    rw [step_preserves_prefix μ κ (by omega) hj.le ω ω' hω]
  · simp only [noiseTerm,dite_eq_right hj]

theorem noise_preserved {n t : ℕ} (htn : t ≤ n) (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) (F : S → ℝ) :
    noise κ F t ω'=noise κ F t ω := by
  apply Finset.sum_congr rfl
  intro j hj
  exact noiseTerm_preserved μ κ ((Finset.mem_range.mp hj).trans_le htn) ω ω' hω F

/-- The accumulated noise has exactly the centered-increment recursion
on every positive-weight transition. -/
theorem noise_rec (F : S → ℝ) (n : ℕ) (ω ω' : FiniteHistory S T)
    (hω : ((chain μ κ).step n ω).weight ω' ≠ 0) :
    noise κ F (n+1) ω'-noise κ F n ω=
      rawIncrement F n ω ω'-((chain μ κ).step n ω).expect (rawIncrement F n ω) := by
  have hsum : noise κ F (n+1) ω'=noise κ F n ω+noiseTerm κ F n ω' := by
    rw [noise,Finset.sum_range_succ]
    change noise κ F n ω'+noiseTerm κ F n ω'=_
    rw [noise_preserved μ κ le_rfl ω ω' hω F]
  rw [hsum]
  by_cases hn : n < T
  · rw [rawIncrement_expect μ κ hn ω F]
    rw [rawIncrement,dite_eq_left hn,noiseTerm,dite_eq_left hn]
    rw [step_preserves_prefix μ κ le_rfl hn.le ω ω' hω]
    ring
  · have hraw : rawIncrement F n ω = (fun _ => 0) := by
      funext ω''
      simp only [rawIncrement,dite_eq_right hn]
    rw [hraw,FiniteLaw.expect_const]
    simp only [noiseTerm,dite_eq_right hn]
    ring

end FiniteHistory
end SingleSpectrum
