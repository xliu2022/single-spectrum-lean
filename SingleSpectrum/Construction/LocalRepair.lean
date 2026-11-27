/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Steiner
public import SingleSpectrum.Probability.FiniteLaw
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Repairing every small forbidden dense configuration

A record consists of a vertex set of size `v+2`, for `v : Fin 95`, and
`v+1` triples on that set. Deleting one selected triple per surviving
record gives 96-local admissibility, and costs at most the number of
records. The probability estimate counts the fixed records before sampling.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

abbrev LocalRecord (N : ℕ) :=
  Σ _v : Fin 95, Σ _S : Finset (Fin N), Finset (Finset (Fin N))

def localRecordChoices (N : ℕ) : Finset (LocalRecord N) :=
  Finset.univ.sigma (fun v : Fin 95 =>
    (Finset.univ.powersetCard (v.val + 2)).sigma (fun S =>
      (S.powersetCard 3).powersetCard (v.val + 1)))

@[simp] theorem mem_localRecordChoices {N : ℕ} {R : LocalRecord N} :
    R ∈ localRecordChoices N ↔
      R.2.1.card = R.1.val + 2 ∧
      R.2.2 ⊆ R.2.1.powersetCard 3 ∧ R.2.2.card = R.1.val + 1 := by
  simp [localRecordChoices,Finset.mem_sigma,Finset.mem_powersetCard]

def localRecords {N : ℕ} (Q : RGraph 3 (Fin N)) : Finset (LocalRecord N) :=
  (localRecordChoices N).filter (fun R => R.2.2 ⊆ Q.edges)

theorem localRecord_triples {N : ℕ} {R : LocalRecord N} (hR : R ∈ localRecordChoices N) :
    ∀ e ∈ R.2.2, e.card = 3 := by
  intro e he
  exact (Finset.mem_powersetCard.mp ((mem_localRecordChoices.mp hR).2.1 he)).2

theorem localRecord_nonempty {N : ℕ} {Q : RGraph 3 (Fin N)}
    {R : LocalRecord N} (hR : R ∈ localRecords Q) : R.2.2.Nonempty := by
  apply Finset.card_pos.mp
  rw [(mem_localRecordChoices.mp (Finset.mem_filter.mp hR).1).2.2]
  omega

noncomputable def localRecordMark {N : ℕ} (Q : RGraph 3 (Fin N))
    (R : localRecords Q) : Finset (Fin N) :=
  Classical.choose (localRecord_nonempty R.property)

theorem localRecordMark_mem {N : ℕ} (Q : RGraph 3 (Fin N)) (R : localRecords Q) :
    localRecordMark Q R ∈ R.val.2.2 :=
  Classical.choose_spec (localRecord_nonempty R.property)

noncomputable def localMarkedEdges {N : ℕ} (Q : RGraph 3 (Fin N)) : Finset (Finset (Fin N)) :=
  Finset.univ.image (localRecordMark Q)

theorem localMarkedEdges_subset {N : ℕ} (Q : RGraph 3 (Fin N)) :
    localMarkedEdges Q ⊆ Q.edges := by
  intro e he
  obtain ⟨R,_,rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_filter.mp R.property).2 (localRecordMark_mem Q R)

noncomputable def localRepair {N : ℕ} (Q : RGraph 3 (Fin N)) : RGraph 3 (Fin N) where
  edges := Q.edges \ localMarkedEdges Q
  uniform := fun e he => Q.uniform e (Finset.mem_sdiff.mp he).1

theorem localRepair_subset {N : ℕ} (Q : RGraph 3 (Fin N)) :
    (localRepair Q).edges ⊆ Q.edges := Finset.sdiff_subset

theorem localRepair_edge_count {N : ℕ} (Q : RGraph 3 (Fin N)) :
    (Q.edges.card : ℝ) - ((localRecords Q).card : ℝ) ≤ ((localRepair Q).edges.card : ℝ) := by
  have hcard : (localMarkedEdges Q).card ≤ (localRecords Q).card := by
    simpa only [localMarkedEdges,Finset.card_univ,Fintype.card_coe] using
      (Finset.card_image_le (s := (Finset.univ : Finset (localRecords Q)))
        (f := localRecordMark Q))
  have heq := Finset.card_sdiff_add_card_eq_card (localMarkedEdges_subset Q)
  have hcard' : ((localMarkedEdges Q).card : ℝ) ≤ (localRecords Q).card := by exact_mod_cast hcard
  have heq' : ((localRepair Q).edges.card : ℝ) + (localMarkedEdges Q).card = Q.edges.card := by
    exact_mod_cast heq
  linarith

/-- One deletion from each recorded collection removes every local violation. -/
theorem localRepair_locallyAdmissible {N : ℕ} (Q : RGraph 3 (Fin N))
    (hQ : Q.CodegreeLe 2) : (localRepair Q).LocallyAdmissible 96 := by
  refine ⟨hQ.mono (localRepair_subset Q),?_⟩
  intro S hS hS96
  by_contra hsmall
  have hcount : S.card - 1 ≤ ((localRepair Q).induce S).edges.card := by omega
  obtain ⟨E,hEsub,hEcard⟩ := Finset.exists_subset_card_eq hcount
  let v : Fin 95 := ⟨S.card - 2,by omega⟩
  let R : LocalRecord N := ⟨v,S,E⟩
  have hchoice : R ∈ localRecordChoices N := by
    apply mem_localRecordChoices.mpr
    refine ⟨?_,?_,?_⟩
    · change S.card = (S.card - 2) + 2
      omega
    · intro e he
      obtain ⟨heQ,heS⟩ := mem_induce.mp (hEsub he)
      exact Finset.mem_powersetCard.mpr ⟨heS,(localRepair Q).uniform e heQ⟩
    · change E.card = (S.card - 2) + 1
      omega
  have hrecord : R ∈ localRecords Q := by
    apply Finset.mem_filter.mpr
    refine ⟨hchoice,?_⟩
    intro e he
    exact localRepair_subset Q (mem_induce.mp (hEsub he)).1
  let R' : localRecords Q := ⟨R,hrecord⟩
  have hmarkE : localRecordMark Q R' ∈ E := localRecordMark_mem Q R'
  have hmarkQ : localRecordMark Q R' ∈ (localRepair Q).edges :=
    (mem_induce.mp (hEsub hmarkE)).1
  have hmarked : localRecordMark Q R' ∈ localMarkedEdges Q :=
    Finset.mem_image.mpr ⟨R',Finset.mem_univ _,rfl⟩
  exact (Finset.mem_sdiff.mp hmarkQ).2 hmarked

noncomputable def localRecordConstant (C : ℝ) : ℝ :=
  ∑ v : Fin 95, (((v.val+2).choose 3).choose (v.val+1) : ℝ) * C ^ (v.val+1)

theorem localRecordConstant_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ localRecordConstant C :=
  Finset.sum_nonneg (fun _v _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC _))

/-- The first-moment estimate for all records of sizes 2 through 96. -/
theorem expect_localRecords_le {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    {N : ℕ} (Q : Ω → RGraph 3 (Fin N)) {C : ℝ} (hC : 0 ≤ C) (hN : 0 < N)
    (hspread : ∀ E : Finset (Finset (Fin N)), (∀ e ∈ E, e.card = 3) →
      μ.event (fun ω => E ⊆ (Q ω).edges) ≤ (C / (N : ℝ)) ^ E.card) :
    μ.expect (fun ω => ((localRecords (Q ω)).card : ℝ)) ≤
      localRecordConstant C * (N : ℝ) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : 0 ≤ C / (N : ℝ) := div_nonneg hC hN'.le
  have hlin := μ.expect_card_filter (localRecordChoices N)
    (fun R ω => R.2.2 ⊆ (Q ω).edges)
  change μ.expect (fun ω => ((localRecords (Q ω)).card : ℝ)) = _ at hlin
  rw [hlin]
  calc
    _ ≤ ∑ R ∈ localRecordChoices N, (C / (N : ℝ)) ^ R.2.2.card := by
      apply Finset.sum_le_sum
      intro R hR
      exact hspread R.2.2 (localRecord_triples hR)
    _ = ∑ v : Fin 95, (N.choose (v.val+2) : ℝ) *
        (((v.val+2).choose 3).choose (v.val+1) : ℝ) *
        (C / (N : ℝ)) ^ (v.val+1) := by
      rw [localRecordChoices,Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_sigma]
      calc
        _ = ∑ _S ∈ (Finset.univ : Finset (Fin N)).powersetCard (v.val+2),
            (((v.val+2).choose 3).choose (v.val+1) : ℝ) *
            (C / (N : ℝ)) ^ (v.val+1) := by
          apply Finset.sum_congr rfl
          intro S hS
          have hScard := (Finset.mem_powersetCard.mp hS).2
          have hsum : (∑ E ∈ (S.powersetCard 3).powersetCard (v.val+1),
              (C / (N : ℝ)) ^ E.card) =
              ∑ _E ∈ (S.powersetCard 3).powersetCard (v.val+1),
                (C / (N : ℝ)) ^ (v.val+1) := by
            apply Finset.sum_congr rfl
            intro E hE
            rw [(Finset.mem_powersetCard.mp hE).2]
          rw [hsum]
          simp only [Finset.sum_const,Finset.card_powersetCard,hScard,nsmul_eq_mul]
        _ = _ := by simp [mul_assoc]
    _ ≤ ∑ v : Fin 95, (N : ℝ)^(v.val+2) *
        (((v.val+2).choose 3).choose (v.val+1) : ℝ) *
        (C / (N : ℝ)) ^ (v.val+1) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.choose_le_pow N (v.val+2)
    _ = localRecordConstant C * (N : ℝ) := by
      rw [localRecordConstant,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      have hpow : (N : ℝ)^(v.val+2) * (C / (N : ℝ)) ^ (v.val+1) =
          C^(v.val+1) * (N : ℝ) := by
        rw [show v.val+2 = (v.val+1)+1 by omega,pow_succ,div_pow]
        field_simp [hN'.ne']
      calc
        _ = (((v.val+2).choose 3).choose (v.val+1) : ℝ) *
            ((N : ℝ)^(v.val+2) * (C / (N : ℝ)) ^ (v.val+1)) := by ring
        _ = _ := by rw [hpow]; ring

end SingleSpectrum
