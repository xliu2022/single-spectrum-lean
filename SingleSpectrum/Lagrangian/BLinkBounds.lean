/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.BNeighborhoods
public import SingleSpectrum.Lagrangian.WeightedMantel
public import SingleSpectrum.Lagrangian.Stationarity

/-! # Exact weighted link counts for the four-edge `B` argument -/

@[expose] public section

namespace SingleSpectrum.RGraph

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def linkBetween (H : RGraph 3 V) (x : V → ℝ) (v : V) (s t : Finset V) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ t, if H.tripleAdjacent v a b then x a * x b else 0

omit [Fintype V] in
theorem linkBetween_nonneg (H : RGraph 3 V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (v : V) (s t : Finset V) : 0 ≤ H.linkBetween x v s t := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact mul_nonneg (hx a) (hx b)
  · exact le_rfl

omit [Fintype V] in
theorem linkBetween_symm (H : RGraph 3 V) (x : V → ℝ) (v : V) (s t : Finset V) :
    H.linkBetween x v s t = H.linkBetween x v t s := by
  unfold linkBetween
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [H.tripleAdjacent_swap_right v b a]
  split_ifs <;> ring

omit [Fintype V] in
theorem linkBetween_le_mass_mul_mass (H : RGraph 3 V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) (v : V) (s t : Finset V) :
    H.linkBetween x v s t ≤ (∑ a ∈ s, x a) * (∑ b ∈ t, x b) := by
  unfold linkBetween
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hx a) (hx b)

omit [Fintype V] in
theorem linkBetween_union_left (H : RGraph 3 V) (x : V → ℝ) (v : V)
    {s t : Finset V} (hst : Disjoint s t) (q : Finset V) :
    H.linkBetween x v (s ∪ t) q = H.linkBetween x v s q + H.linkBetween x v t q := by
  exact Finset.sum_union hst

omit [Fintype V] in
theorem linkBetween_union_right (H : RGraph 3 V) (x : V → ℝ) (v : V)
    (q : Finset V) {s t : Finset V} (hst : Disjoint s t) :
    H.linkBetween x v q (s ∪ t) = H.linkBetween x v q s + H.linkBetween x v q t := by
  rw [linkBetween_symm H x v q (s ∪ t), linkBetween_union_left H x v hst q,
    linkBetween_symm H x v s q, linkBetween_symm H x v t q]

theorem linkBetween_eq_rowSum (H : RGraph 3 V) (x : V → ℝ) (v : V) (s : Finset V) :
    H.linkBetween x v s Finset.univ = ∑ a ∈ s, x a * H.pairNeighborhoodMass x v a := by
  unfold linkBetween pairNeighborhoodMass
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

theorem linkBetween_rowSum_le (H : RGraph 3 V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {α : ℝ}
    (hmax : ∀ a b, H.pairNeighborhoodMass x a b ≤ α) (v : V) (s : Finset V) :
    H.linkBetween x v s Finset.univ ≤ α * ∑ a ∈ s, x a := by
  rw [linkBetween_eq_rowSum]
  calc
    _ ≤ ∑ a ∈ s, x a * α :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hmax v a) (hx a))
    _ = _ := by rw [← Finset.sum_mul]; ring

omit [Fintype V] in
theorem pair_mem_linkAt_iff (H : RGraph 3 V) (v a b : V) :
    {a, b} ∈ (H.linkAt v).edges ↔ H.tripleAdjacent v a b := by
  have hh := H.tupleRange_cons_mem_iff v ![a, b]
  simpa [tripleAdjacent, tupleRange_cons, tupleRange, Fin.univ_succ] using hh.symm

theorem linkBetween_univ_eq_polynomial (H : RGraph 3 V) (x : V → ℝ) (v : V) :
    H.linkBetween x v Finset.univ Finset.univ = (H.linkAt v).polynomial x := by
  rw [polynomial_two_eq_ordered_pairs]
  unfold linkBetween
  simp_rw [pair_mem_linkAt_iff]

omit [Fintype V] in
theorem linkBetween_self_eq_restrict_polynomial (H : RGraph 3 V) (x : V → ℝ)
    (v : V) (s : Finset V) :
    H.linkBetween x v s s =
      ((H.linkAt v).restrict s).polynomial (fun a : s => x a.val) := by
  rw [polynomial_two_eq_ordered_pairs]
  simp only [mem_restrict, Finset.image_insert, Finset.image_singleton, pair_mem_linkAt_iff]
  let F : V → V → ℝ := fun a b => if H.tripleAdjacent v a b then x a * x b else 0
  change (∑ a ∈ s, ∑ b ∈ s, F a b) = _
  calc
    _ = ∑ a : s, ∑ b ∈ s, F a.val b :=
      (Finset.sum_coe_sort s (fun a => ∑ b ∈ s, F a b)).symm
    _ = ∑ a : s, ∑ b : s, F a.val b.val := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Finset.sum_coe_sort s (F a.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : H.tripleAdjacent v a.val b.val <;> simp [F, h]

omit [Fintype V] in
/-- Rotate the roles of the three vertices in a weighted triple count. -/
theorem linkBetween_weighted_rotate (H : RGraph 3 V) (x : V → ℝ)
    (A B C : Finset V) :
    (∑ a ∈ A, x a * H.linkBetween x a B C) =
      ∑ c ∈ C, x c * H.linkBetween x c A B := by
  unfold linkBetween
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B,
        x a * (if H.tripleAdjacent a b c then x b * x c else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B,
        x a * (if H.tripleAdjacent a b c then x b * x c else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [(H.tripleAdjacent_cycle a b c).trans (H.tripleAdjacent_cycle b c a)]
      split_ifs <;> ring

omit [Fintype V] in
/-- Enough weighted `AAC` triples force a triangle in the link of a vertex
of `C`. This is the exact homomorphism replacement for the counting lemma
used to start the original `F_t` argument. -/
theorem exists_link_triangle_of_cross_lower {H : RGraph 3 V} {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {A C : Finset V} {α γ L : ℝ}
    (hα : ∑ a ∈ A, x a = α) (hγ : ∑ c ∈ C, x c = γ) (hαpos : 0 < α)
    (hmargin : α * γ / 2 < L)
    (hcross : ∀ a ∈ A, L ≤ H.linkBetween x a A C) :
    ∃ c ∈ C, Nonempty (Hom (complete : RGraph 2 (Fin 3)) ((H.linkAt c).restrict A)) := by
  classical
  by_contra hn
  have hdiag (c : V) (hc : c ∈ C) : H.linkBetween x c A A ≤ α ^ 2 / 2 := by
    rw [linkBetween_self_eq_restrict_polynomial]
    have hh := polynomial_le_mass_sq_half_of_no_triangle (fun h => hn ⟨c, hc, h⟩)
      (fun a : A => hx a.val)
    simpa only [Finset.sum_coe_sort, hα] using hh
  have hupper : (∑ c ∈ C, x c * H.linkBetween x c A A) ≤ γ * (α ^ 2 / 2) := by
    calc
      _ ≤ ∑ c ∈ C, x c * (α ^ 2 / 2) :=
        Finset.sum_le_sum (fun c hc => mul_le_mul_of_nonneg_left (hdiag c hc) (hx c))
      _ = _ := by rw [← Finset.sum_mul, hγ]
  have hlower : α * L ≤ ∑ a ∈ A, x a * H.linkBetween x a A C := by
    calc
      _ = ∑ a ∈ A, x a * L := by rw [← Finset.sum_mul, hα]
      _ ≤ _ := Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (hcross a ha) (hx a))
  rw [H.linkBetween_weighted_rotate x A A C] at hlower
  have hstrict := mul_lt_mul_of_pos_left hmargin hαpos
  nlinarith

omit [Fintype V] in
theorem polynomial_linkAt_eq_vertexCoefficient (H : RGraph 3 V) (x : V → ℝ) (v : V) :
    (H.linkAt v).polynomial x = 2 * H.vertexCoefficient x v := by
  have hinj : ∀ e ∈ H.edges.filter (fun e => v ∈ e),
      ∀ e' ∈ H.edges.filter (fun e => v ∈ e), e.erase v = e'.erase v → e = e' := by
    intro e he e' he' h
    exact erase_injOn_containing v (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp he').2 h
  change ((2 : ℕ).factorial : ℝ) *
    (∑ a ∈ (H.edges.filter (fun e => v ∈ e)).image (fun e => e.erase v), ∏ z ∈ a, x z) = _
  rw [Finset.sum_image hinj, Finset.sum_filter]
  norm_num [vertexCoefficient]

theorem IsOptimal.linkBetween_univ_eq_lagrangian {H : RGraph 3 V} {x : V → ℝ}
    (hx : H.IsOptimal x) {v : V} (hv : 0 < x v) :
    H.linkBetween x v Finset.univ Finset.univ = H.lagrangian := by
  rw [linkBetween_univ_eq_polynomial, polynomial_linkAt_eq_vertexCoefficient]
  have h := hx.factorial_mul_vertexCoefficient hv
  norm_num at h
  linarith

omit [Fintype V] in
theorem IndependentOn.linkBetween_self_eq_zero {H : RGraph 3 V} {s : Finset V}
    (hs : H.IndependentOn s) {v : V} (hv : v ∈ s) (x : V → ℝ) :
    H.linkBetween x v s s = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  simp only [hs.no_triple hv ha hb, ite_false]

/-- Split both link coordinates at a finite cut. -/
theorem linkBetween_cut_decomposition (H : RGraph 3 V) (x : V → ℝ) (v : V)
    (s : Finset V) :
    H.linkBetween x v Finset.univ Finset.univ =
      H.linkBetween x v s s + 2 * H.linkBetween x v s sᶜ +
        H.linkBetween x v sᶜ sᶜ := by
  have hd : Disjoint s sᶜ := disjoint_compl_right
  calc
    _ = H.linkBetween x v (s ∪ sᶜ) (s ∪ sᶜ) := by rw [Finset.union_compl]
    _ = _ := by
      rw [linkBetween_union_left H x v hd, linkBetween_union_right H x v s hd,
        linkBetween_union_right H x v sᶜ hd, linkBetween_symm H x v sᶜ s]
      ring

theorem linkBetween_row_decomposition (H : RGraph 3 V) (x : V → ℝ) (v : V)
    (s : Finset V) :
    H.linkBetween x v s Finset.univ = H.linkBetween x v s s + H.linkBetween x v s sᶜ := by
  nth_rw 1 [← Finset.union_compl s]
  exact linkBetween_union_right H x v s disjoint_compl_right

/-- Equation (1) of the weighted argument, with no limiting error. -/
theorem linkBetween_cut_lower_of_independent {H : RGraph 3 V} {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) {s : Finset V} (hs : H.IndependentOn s)
    {α δ : ℝ} (hα : ∑ a ∈ s, x a = α)
    (hmax : ∀ a b, H.pairNeighborhoodMass x a b ≤ α)
    {v : V} (hv : v ∈ s) (hδ : H.linkBetween x v Finset.univ Finset.univ = δ) :
    δ - α * (1 - α) ≤ H.linkBetween x v s sᶜ := by
  have hmass : ∑ a ∈ sᶜ, x a = 1 - α := by
    have hh := Finset.sum_add_sum_compl s x
    rw [hα, hx.2] at hh
    linarith
  have hfull := H.linkBetween_cut_decomposition x v s
  have hrow := H.linkBetween_row_decomposition x v sᶜ
  have hzero := hs.linkBetween_self_eq_zero hv x
  have hle := H.linkBetween_rowSum_le hx.1 hmax v sᶜ
  rw [hmass] at hle
  simp only [compl_compl, linkBetween_symm H x v sᶜ s] at hrow
  linarith

omit [Fintype V] in
theorem linkBetween_union_square (H : RGraph 3 V) (x : V → ℝ) (v : V)
    {s t : Finset V} (hst : Disjoint s t) :
    H.linkBetween x v (s ∪ t) (s ∪ t) =
      H.linkBetween x v s s + 2 * H.linkBetween x v s t + H.linkBetween x v t t := by
  rw [linkBetween_union_left H x v hst, linkBetween_union_right H x v s hst,
    linkBetween_union_right H x v t hst, linkBetween_symm H x v t s]
  ring

/-- Equation (7) of the weighted argument, using the second independent part. -/
theorem linkBetween_cut_lower_of_second_independent {H : RGraph 3 V} {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) {A B C : Finset V} (hBC : Disjoint B C)
    (hcover : B ∪ C = Aᶜ) (hC : H.IndependentOn C)
    {α β γ δ : ℝ} (hα : ∑ a ∈ A, x a = α) (hβ : ∑ b ∈ B, x b = β)
    (hγ : ∑ c ∈ C, x c = γ)
    (hmax : ∀ a b, H.pairNeighborhoodMass x a b ≤ α)
    {v : V} (hv : v ∈ C) (hδ : H.linkBetween x v Finset.univ Finset.univ = δ) :
    δ - α ^ 2 - 2 * β * γ - β ^ 2 ≤ H.linkBetween x v A Aᶜ := by
  have hrow := H.linkBetween_rowSum_le hx hmax v A
  rw [hα] at hrow
  have hBB := H.linkBetween_le_mass_mul_mass hx v B B
  have hBC' := H.linkBetween_le_mass_mul_mass hx v B C
  rw [hβ] at hBB
  rw [hβ, hγ] at hBC'
  have hzero := hC.linkBetween_self_eq_zero hv x
  have hdiag : H.linkBetween x v Aᶜ Aᶜ ≤ β ^ 2 + 2 * β * γ := by
    rw [← hcover, linkBetween_union_square H x v hBC, hzero]
    nlinarith
  have hfull := H.linkBetween_cut_decomposition x v A
  have hroweq := H.linkBetween_row_decomposition x v A
  nlinarith

omit [Fintype V] in
/-- Count a family of links over a Cartesian pair set, counting repeated
vertex labels separately. -/
theorem sum_linkBetween_labels_le {I : Type*} [Fintype I] [DecidableEq I]
    (H : RGraph 3 V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (f : I → V) (s t : Finset V) (m : ℕ)
    (hcount : ∀ a ∈ s, ∀ b ∈ t,
      (Finset.univ.filter (fun i => H.tripleAdjacent a b (f i))).card ≤ m) :
    (∑ i, H.linkBetween x (f i) s t) ≤
      (m : ℝ) * (∑ a ∈ s, x a) * (∑ b ∈ t, x b) := by
  have heq : (∑ i, H.linkBetween x (f i) s t) =
      ∑ a ∈ s, ∑ b ∈ t,
        ((Finset.univ.filter (fun i => H.tripleAdjacent a b (f i))).card : ℝ) *
          (x a * x b) := by
    unfold linkBetween
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hterm (i : I) :
        (if H.tripleAdjacent (f i) a b then x a * x b else 0) =
          (if H.tripleAdjacent a b (f i) then x a * x b else 0) := by
      simp only [H.tripleAdjacent_cycle (f i) a b]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ s, ∑ b ∈ t, (m : ℝ) * (x a * x b) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount a ha b hb)
        (mul_nonneg (hx a) (hx b))
    _ = _ := by
      simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      exact congrArg (fun z : ℝ => z * ∑ b ∈ t, x b) (Finset.mul_sum s x (m : ℝ)).symm

theorem sum_linkBetween_labels_le_of_noHom {I : Type*} [Fintype I] [DecidableEq I]
    {H : RGraph 3 V} (hB : ¬ Nonempty (Hom fourEdgeB H))
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (f : I → V) (m : ℕ)
    (hcover : ∀ S : Finset I, m + 1 ≤ S.card → ∃ e ∈ H.edges, e ⊆ S.image f)
    (s t : Finset V) :
    (∑ i, H.linkBetween x (f i) s t) ≤
      (m : ℝ) * (∑ a ∈ s, x a) * (∑ b ∈ t, x b) :=
  sum_linkBetween_labels_le H hx f s t m
    (fun a _ b _ => card_adjacent_labels_le hB f m hcover a b)

end SingleSpectrum.RGraph
