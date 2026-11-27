/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.LocalRepair
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# The medium-set union bound in Lemma 4.1

The binomial estimate follows directly from the exponential series bound.
After choosing a small fixed `δ`, the failure probability for each size `s`
is at most `2⁻ˢ`. The finite geometric sum is at most one half. This fixed
bound suffices for the first-moment selection and avoids unnecessary
asymptotic probability notation.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

theorem choose_le_exp_pow (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : ((k : ℝ)^k / (k.factorial : ℝ)) ≤ (Real.exp 1)^k := by
    simpa only [← Real.exp_nat_mul, mul_one] using
      Real.pow_div_factorial_le_exp (k : ℝ) (show (0:ℝ) ≤ k by positivity) k
  have hm := mul_le_mul_of_nonneg_left hfac
    (pow_nonneg (div_nonneg (Nat.cast_nonneg n) hk'.le) k)
  calc
    (n.choose k : ℝ) ≤ (n : ℝ)^k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ = ((n : ℝ)/(k : ℝ))^k * ((k : ℝ)^k/(k.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [hk'.ne',show (k.factorial : ℝ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k]
    _ ≤ ((n : ℝ)/(k : ℝ))^k * (Real.exp 1)^k := hm
    _ = (Real.exp 1 * (n : ℝ)/(k : ℝ))^k := by
      rw [← mul_pow]
      congr 1
      ring

def mediumEdgeThreshold (s : ℕ) : ℕ := s*s/48+1

theorem mediumEdgeThreshold_pos (s : ℕ) : 0 < mediumEdgeThreshold s := by
  unfold mediumEdgeThreshold
  omega

theorem mediumEdgeThreshold_ge_real (s : ℕ) :
    (s : ℝ)^2/48 ≤ (mediumEdgeThreshold s : ℝ) := by
  have hrem := Nat.mod_lt (s*s) (by decide : 0 < 48)
  have hdiv := Nat.mod_add_div (s*s) 48
  have h : s*s ≤ 48 * (s*s/48+1) := by omega
  have h' : (s : ℝ)*(s : ℝ) ≤ 48 * (mediumEdgeThreshold s : ℝ) := by
    exact_mod_cast h
  nlinarith

theorem mediumEdgeThreshold_ge_two_mul {s : ℕ} (hs : 96 ≤ s) :
    2*s ≤ mediumEdgeThreshold s := by
  have hm : (2*s)*48 ≤ s*s := by nlinarith
  have hd := (Nat.le_div_iff_mul_le (by decide : 0 < 48)).mpr hm
  unfold mediumEdgeThreshold
  omega

theorem mediumEdgeThreshold_le_of_violation {s a : ℕ}
    (h : (s : ℝ)^2/48 < (a : ℝ)) : mediumEdgeThreshold s ≤ a := by
  by_contra hn
  have hle : a ≤ s*s/48 := by unfold mediumEdgeThreshold at hn; omega
  have hle' : (a : ℝ) ≤ ((s*s/48 : ℕ) : ℝ) := by exact_mod_cast hle
  have hdiv : ((s*s/48 : ℕ) : ℝ) ≤ (s : ℝ)^2/48 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,pow_two] using
      (Nat.cast_div_le (α := ℝ) (m := s*s) (n := 48))
  linarith

noncomputable def mediumUnionConstant (C : ℝ) : ℝ :=
  Real.exp 1 * (8 * Real.exp 1 * C)^2

noncomputable def mediumSparsityDelta (C : ℝ) : ℝ :=
  min (1/2) (min (1/(8*Real.exp 1*C)) (1/(2*mediumUnionConstant C)))

theorem mediumSparsityDelta_properties {C : ℝ} (hC : 0 < C) :
    0 < mediumSparsityDelta C ∧ mediumSparsityDelta C < 1 ∧
    (8*Real.exp 1*C) * mediumSparsityDelta C ≤ 1 ∧
    mediumUnionConstant C * mediumSparsityDelta C ≤ 1/2 := by
  have hA : 0 < 8*Real.exp 1*C := by positivity
  have hD : 0 < mediumUnionConstant C := by unfold mediumUnionConstant; positivity
  have hδ0 : 0 < mediumSparsityDelta C := by
    unfold mediumSparsityDelta
    apply lt_min (by norm_num)
    exact lt_min (by positivity) (by positivity)
  have hδ1 : mediumSparsityDelta C ≤ (1/2 : ℝ) := min_le_left _ _
  have hδA : mediumSparsityDelta C ≤ 1/(8*Real.exp 1*C) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδD : mediumSparsityDelta C ≤ 1/(2*mediumUnionConstant C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hA' := (le_div_iff₀ hA).mp hδA
  have hD' := (le_div_iff₀ (mul_pos (by norm_num) hD)).mp hδD
  refine ⟨hδ0,hδ1.trans_lt (by norm_num),?_,?_⟩ <;> nlinarith

/-- The scalar estimate in equation (4.4). -/
theorem medium_spread_coefficient_le {N s : ℕ} {C δ : ℝ}
    (hN : 0 < N) (hs : 96 ≤ s) (hC : 0 ≤ C)
    (hsδ : (s : ℝ) ≤ δ*(N : ℝ))
    (hδA : (8*Real.exp 1*C)*δ ≤ 1)
    (hδD : mediumUnionConstant C*δ ≤ 1/2) :
    (N.choose s : ℝ) * ((s.choose 3).choose (mediumEdgeThreshold s) : ℝ) *
        (C/(N : ℝ))^(mediumEdgeThreshold s) ≤ (1/2 : ℝ)^s := by
  let h := mediumEdgeThreshold s
  let A := 8*Real.exp 1*C
  let D := mediumUnionConstant C
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh : 0 < h := mediumEdgeThreshold_pos s
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D,mediumUnionConstant]; positivity
  have hbase0 : 0 ≤ A*(s : ℝ)/(N : ℝ) := by positivity
  have hbase1 : A*(s : ℝ)/(N : ℝ) ≤ 1 := by
    apply (div_le_one hN').mpr
    have h1 := mul_le_mul_of_nonneg_left hsδ hA
    have h2 := mul_le_mul_of_nonneg_right hδA hN'.le
    change A*δ ≤ 1 at hδA
    nlinarith
  have hfinal : D*(s : ℝ)/(N : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hN').mpr
    have h1 := mul_le_mul_of_nonneg_left hsδ hD
    have h2 := mul_le_mul_of_nonneg_right hδD hN'.le
    change D*δ ≤ 1/2 at hδD
    nlinarith
  have hchoose : (s.choose 3 : ℝ) ≤ (s : ℝ)^3/6 := by
    exact Nat.choose_le_pow_div (α := ℝ) 3 s
  have hthreshold : (s : ℝ)^2/48 ≤ (h : ℝ) := mediumEdgeThreshold_ge_real s
  have hratio : (s.choose 3 : ℝ)/(h : ℝ) ≤ 8*(s : ℝ) := by
    apply (div_le_iff₀ hh').mpr
    have hm := mul_le_mul_of_nonneg_right hthreshold (show 0 ≤ 8*(s : ℝ) by positivity)
    nlinarith
  have hinner : (Real.exp 1 * (s.choose 3 : ℝ)/(h : ℝ))*(C/(N : ℝ)) ≤
      A*(s : ℝ)/(N : ℝ) := by
    calc
      _ = (Real.exp 1*C/(N : ℝ))*((s.choose 3 : ℝ)/(h : ℝ)) := by ring
      _ ≤ (Real.exp 1*C/(N : ℝ))*(8*(s : ℝ)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by dsimp [A]; ring
  have houter0 : 0 ≤ (Real.exp 1*(N : ℝ)/(s : ℝ))^s := by positivity
  have hinner0 : 0 ≤ (Real.exp 1*(s.choose 3 : ℝ)/(h : ℝ))*(C/(N : ℝ)) := by positivity
  change (N.choose s : ℝ)*((s.choose 3).choose h : ℝ)*(C/(N : ℝ))^h ≤ _
  calc
    _ ≤ (Real.exp 1*(N : ℝ)/(s : ℝ))^s *
        (Real.exp 1*(s.choose 3 : ℝ)/(h : ℝ))^h * (C/(N : ℝ))^h := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (choose_le_exp_pow N s (by omega))
        (choose_le_exp_pow (s.choose 3) h hh) (Nat.cast_nonneg _) houter0
    _ = (Real.exp 1*(N : ℝ)/(s : ℝ))^s *
        ((Real.exp 1*(s.choose 3 : ℝ)/(h : ℝ))*(C/(N : ℝ)))^h := by
      rw [mul_assoc,← mul_pow]
    _ ≤ (Real.exp 1*(N : ℝ)/(s : ℝ))^s * (A*(s : ℝ)/(N : ℝ))^h :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hinner0 hinner h) houter0
    _ ≤ (Real.exp 1*(N : ℝ)/(s : ℝ))^s * (A*(s : ℝ)/(N : ℝ))^(2*s) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hbase0 hbase1 (mediumEdgeThreshold_ge_two_mul hs)) houter0
    _ = (D*(s : ℝ)/(N : ℝ))^s := by
      rw [pow_mul,← mul_pow]
      congr 1
      dsimp [D,mediumUnionConstant,A]
      field_simp [hN'.ne',hs'.ne']
    _ ≤ (1/2 : ℝ)^s := pow_le_pow_left₀ (by positivity) hfinal s

section Probability

variable {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
  {N : ℕ} (Q : Ω → RGraph 3 (Fin N)) {C : ℝ}

theorem event_induce_card_ge_le (_hC : 0 ≤ C)
    (hspread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
      μ.event (fun ω => E ⊆ (Q ω).edges) ≤ (C/(N : ℝ))^E.card)
    (S : Finset (Fin N)) (h : ℕ) :
    μ.event (fun ω => h ≤ ((Q ω).induce S).edges.card) ≤
      ((S.card.choose 3).choose h : ℝ)*(C/(N : ℝ))^h := by
  classical
  have hcover := μ.event_mono (P := fun ω => h ≤ ((Q ω).induce S).edges.card)
    (Q := fun ω => ∃ E ∈ (S.powersetCard 3).powersetCard h, E ⊆ (Q ω).edges) (by
      intro ω hω
      obtain ⟨E,hE,hcard⟩ := Finset.exists_subset_card_eq hω
      refine ⟨E,Finset.mem_powersetCard.mpr ⟨?_,hcard⟩,?_⟩
      · intro e he
        obtain ⟨heQ,heS⟩ := mem_induce.mp (hE he)
        exact Finset.mem_powersetCard.mpr ⟨heS,(Q ω).uniform e heQ⟩
      · intro e he
        exact (mem_induce.mp (hE he)).1)
  calc
    _ ≤ ∑ E ∈ (S.powersetCard 3).powersetCard h, μ.event (fun ω => E ⊆ (Q ω).edges) :=
      hcover.trans (μ.event_exists_le_sum _ _)
    _ ≤ ∑ _E ∈ (S.powersetCard 3).powersetCard h, (C/(N : ℝ))^h := by
      apply Finset.sum_le_sum
      intro E hE
      have hsub := (Finset.mem_powersetCard.mp hE).1
      simpa only [(Finset.mem_powersetCard.mp hE).2] using
        hspread E (fun e he => (Finset.mem_powersetCard.mp (hsub he)).2)
    _ = _ := by simp

theorem event_exists_set_card_ge_le (hC : 0 ≤ C)
    (hspread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
      μ.event (fun ω => E ⊆ (Q ω).edges) ≤ (C/(N : ℝ))^E.card)
    (s h : ℕ) :
    μ.event (fun ω => ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
      h ≤ ((Q ω).induce S).edges.card) ≤
      (N.choose s : ℝ)*((s.choose 3).choose h : ℝ)*(C/(N : ℝ))^h := by
  apply (μ.event_exists_le_sum _ _).trans
  calc
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
        ((s.choose 3).choose h : ℝ)*(C/(N : ℝ))^h := by
      apply Finset.sum_le_sum
      intro S hS
      simpa only [(Finset.mem_powersetCard.mp hS).2] using
        event_induce_card_ge_le μ Q hC hspread S h
    _ = _ := by simp [mul_assoc]

def MediumSparsityFailure (δ : ℝ) (H : RGraph 3 (Fin N)) : Prop :=
  ∃ S : Finset (Fin N), 96 ≤ S.card ∧ (S.card : ℝ) ≤ δ*(N : ℝ) ∧
    (S.card : ℝ)^2/48 < ((H.induce S).edges.card : ℝ)

/-- The geometric union bound supplies a fixed positive chance of all
medium-set bounds holding at once. -/
theorem mediumSparsityFailure_probability_le_half (hC : 0 < C) (hN : 0 < N)
    (hspread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
      μ.event (fun ω => E ⊆ (Q ω).edges) ≤ (C/(N : ℝ))^E.card) :
    μ.event (fun ω => MediumSparsityFailure (mediumSparsityDelta C) (Q ω)) ≤ 1/2 := by
  classical
  obtain ⟨hδ0,hδ1,hδA,hδD⟩ := mediumSparsityDelta_properties hC
  have hcover : μ.event (fun ω => MediumSparsityFailure (mediumSparsityDelta C) (Q ω)) ≤
      μ.event (fun ω => ∃ s ∈ Finset.Ico 96 (N+1),
        (s : ℝ) ≤ mediumSparsityDelta C*(N : ℝ) ∧
        ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          mediumEdgeThreshold s ≤ ((Q ω).induce S).edges.card) := by
    apply μ.event_mono
    intro ω hω
    obtain ⟨S,hS,hSδ,hviol⟩ := hω
    have hSN : S.card ≤ N := by simpa using Finset.card_le_univ S
    exact ⟨S.card,Finset.mem_Ico.mpr ⟨hS,by omega⟩,hSδ,S,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
      mediumEdgeThreshold_le_of_violation hviol⟩
  calc
    _ ≤ ∑ s ∈ Finset.Ico 96 (N+1), μ.event (fun ω =>
        (s : ℝ) ≤ mediumSparsityDelta C*(N : ℝ) ∧
        ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          mediumEdgeThreshold s ≤ ((Q ω).induce S).edges.card) :=
      hcover.trans (μ.event_exists_le_sum _ _)
    _ ≤ ∑ s ∈ Finset.Ico 96 (N+1), (1/2 : ℝ)^s := by
      apply Finset.sum_le_sum
      intro s hs
      by_cases hsδ : (s : ℝ) ≤ mediumSparsityDelta C*(N : ℝ)
      · have hm := μ.event_mono (P := fun ω =>
            (s : ℝ) ≤ mediumSparsityDelta C*(N : ℝ) ∧
            ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              mediumEdgeThreshold s ≤ ((Q ω).induce S).edges.card)
          (Q := fun ω => ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              mediumEdgeThreshold s ≤ ((Q ω).induce S).edges.card)
          (fun _ h => h.2)
        exact (hm.trans (event_exists_set_card_ge_le μ Q hC.le hspread s _)).trans
          (medium_spread_coefficient_le hN (Finset.mem_Ico.mp hs).1 hC.le hsδ hδA hδD)
      · have hz : μ.event (fun ω =>
            (s : ℝ) ≤ mediumSparsityDelta C*(N : ℝ) ∧
            ∃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
              mediumEdgeThreshold s ≤ ((Q ω).induce S).edges.card) = 0 := by
          simp [FiniteLaw.event,hsδ]
        rw [hz]
        positivity
    _ ≤ (1/2 : ℝ)^96 / (1-(1/2)) :=
      geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ ≤ 1/2 := by norm_num

end Probability
end SingleSpectrum
