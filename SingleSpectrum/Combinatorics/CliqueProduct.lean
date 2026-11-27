/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Combinatorics.Rectangle
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fintype

/-!
# Independent sets in products of complete graphs

Vertices are tuples and adjacency means disagreement in every coordinate.
For a positive number of coordinates, independence says that every two members
agree in at least one coordinate.  We use this equivalent formulation below.

The proof of the cardinal bound uses offsets in the cyclic group `Fin q`.
At equality, every clique obtained from coordinatewise permutations is hit
exactly once.  This provides a finite route to the rigidity assertion.
-/

@[expose] public section

namespace SingleSpectrum

open scoped BigOperators

def CliqueProductIndependent {m q : ℕ} (A : Finset (Fin m → Fin q)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∃ i, x i = y i

/-- Offsets after arbitrary independent relabelings of the coordinates. -/
def cliqueOffset {n q : ℕ} [NeZero q]
    (e : Fin (n+1) → Equiv.Perm (Fin q)) (x : Fin (n+1) → Fin q) :
    Fin n → Fin q := fun i => (e i.succ).symm (x i.succ) - (e 0).symm (x 0)

theorem cliqueOffset_injective_on_independent {n q : ℕ} [NeZero q]
    {A : Finset (Fin (n+1) → Fin q)} (hA : CliqueProductIndependent A)
    (e : Fin (n+1) → Equiv.Perm (Fin q)) :
    Function.Injective (fun x : A => cliqueOffset e x.val) := by
  intro x y hxy
  obtain ⟨i, hi⟩ := hA x.val x.property y.val y.property
  have hhead : (e 0).symm (x.val 0) = (e 0).symm (y.val 0) := by
    refine Fin.cases ?_ (fun j hj => ?_) i hi
    · intro hi
      exact congrArg (e 0).symm hi
    · have hd := congrFun hxy j
      dsimp [cliqueOffset] at hd
      rw [hj] at hd
      exact sub_right_inj.mp hd
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (e 0).symm.injective hhead
  · have hd := congrFun hxy j
    dsimp [cliqueOffset] at hd
    rw [hhead] at hd
    exact (e j.succ).symm.injective (sub_left_inj.mp hd)

/-- The sharp independent-set bound in `K_q^(n+1)`. -/
theorem cliqueProduct_card_le_succ {n q : ℕ} [NeZero q]
    {A : Finset (Fin (n+1) → Fin q)} (hA : CliqueProductIndependent A) :
    A.card ≤ q^n := by
  have h := Fintype.card_le_of_injective _
    (cliqueOffset_injective_on_independent hA (fun _ => Equiv.refl _))
  simpa using h

theorem cliqueProduct_card_le {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    {A : Finset (Fin m → Fin q)} (hA : CliqueProductIndependent A) :
    A.card ≤ q^(m-1) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  simpa using cliqueProduct_card_le_succ hA

/-- Equality in the cardinal bound forces each permutation clique to contain
exactly one member of the independent set. -/
theorem cliqueProduct_existsUnique_in_clique {n q : ℕ} [NeZero q]
    {A : Finset (Fin (n+1) → Fin q)} (hA : CliqueProductIndependent A)
    (hcard : A.card = q^n) (e : Fin (n+1) → Equiv.Perm (Fin q)) :
    ∃! a : Fin q, (fun i => e i a) ∈ A := by
  classical
  have hsize : Fintype.card A = Fintype.card (Fin n → Fin q) := by
    simpa using hcard
  have hsurj : Function.Surjective (fun x : A => cliqueOffset e x.val) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cliqueOffset_injective_on_independent hA e, hsize⟩).surjective
  obtain ⟨x, hx⟩ := hsurj (fun _ => 0)
  let a := (e 0).symm (x.val 0)
  have heq : x.val = fun i => e i a := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (e 0).apply_symm_apply (x.val 0) |>.symm
    · have hd := congrFun hx j
      dsimp [cliqueOffset] at hd
      have he := sub_eq_zero.mp hd
      exact (e j.succ).symm.injective (by simpa [a] using he)
  have ha : (fun i => e i a) ∈ A := heq ▸ x.property
  refine ⟨a, ha, ?_⟩
  intro b hb
  obtain ⟨i, hi⟩ := hA (fun i => e i b) hb (fun i => e i a) ha
  exact (e i).injective hi

/-- The sum form of exact clique intersection, used to derive rectangular
identities by swapping two entries of a coordinate permutation. -/
theorem cliqueProduct_indicator_clique_sum {n q : ℕ} [NeZero q]
    {A : Finset (Fin (n+1) → Fin q)} (hA : CliqueProductIndependent A)
    (hcard : A.card = q^n) (e : Fin (n+1) → Equiv.Perm (Fin q)) :
    (∑ a : Fin q, if (fun i => e i a) ∈ A then 1 else 0 : ℕ) = 1 := by
  obtain ⟨a, ha, huniq⟩ := cliqueProduct_existsUnique_in_clique hA hcard e
  have hiff (b : Fin q) : (fun i => e i b) ∈ A ↔ b = a :=
    ⟨huniq b, fun hb => hb ▸ ha⟩
  simp only [hiff]
  simp

/-- Every clique obtained by permuting the symbols independently in each
coordinate has total value one. -/
def PermutationCliqueSumOne {m q : ℕ} (φ : (Fin m → Fin q) → ℕ) : Prop :=
  ∀ e : Fin m → Equiv.Perm (Fin q), ∑ a : Fin q, φ (fun i => e i a) = 1

private theorem exists_perm_two_points {α : Type*} [Fintype α]
    {i j a b : α} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ e : Equiv.Perm α, e i = a ∧ e j = b := by
  classical
  have hf : Function.Injective ![i,j] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  have hg : Function.Injective ![a,b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair ![i,j] ![a,b] hf hg
  exact ⟨e, by simpa using he 0, by simpa using he 1⟩

private theorem two_terms_eq_of_sum_eq {α : Type*} [Fintype α] [DecidableEq α]
    {i j : α} (hij : i ≠ j) (f g : α → ℕ)
    (hsum : ∑ a, f a = ∑ a, g a)
    (hother : ∀ a, a ≠ i → a ≠ j → f a = g a) :
    f i + f j = g i + g j := by
  have hi : i ∈ (Finset.univ : Finset α) := Finset.mem_univ i
  have hj : j ∈ (Finset.univ : Finset α).erase i := by simp [hij.symm]
  have hf₀ := Finset.sum_erase_add (Finset.univ : Finset α) f hi
  have hg₀ := Finset.sum_erase_add (Finset.univ : Finset α) g hi
  have hf₁ := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) f hj
  have hg₁ := Finset.sum_erase_add ((Finset.univ : Finset α).erase i) g hj
  have hrest : ∑ a ∈ ((Finset.univ : Finset α).erase i).erase j, f a =
      ∑ a ∈ ((Finset.univ : Finset α).erase i).erase j, g a := by
    apply Finset.sum_congr rfl
    intro a ha
    exact hother a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      (Finset.mem_erase.mp ha).1
  omega

/-- Swapping two entries in one coordinate of a clique gives a rectangular
identity whenever the two remaining tuples disagree everywhere. -/
theorem clique_sum_one_rectangle_adjacent {n q : ℕ} (hq : 2 ≤ q)
    {φ : (Fin (n+1) → Fin q) → ℕ} (hφ : PermutationCliqueSumOne φ)
    {a b : Fin q} (hab : a ≠ b) {u v : Fin n → Fin q}
    (huv : ∀ i, u i ≠ v i) :
    φ (Fin.cons a u) + φ (Fin.cons b v) =
      φ (Fin.cons a v) + φ (Fin.cons b u) := by
  classical
  let i₀ : Fin q := ⟨0, by omega⟩
  let i₁ : Fin q := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [i₀, i₁] at this
    omega
  obtain ⟨e₀, he₀, he₁⟩ := exists_perm_two_points h01 hab
  choose e he0 he1 using fun i => exists_perm_two_points h01 (huv i)
  let E : Fin (n+1) → Equiv.Perm (Fin q) := Fin.cons e₀ e
  let E' : Fin (n+1) → Equiv.Perm (Fin q) :=
    Fin.cons ((Equiv.swap i₀ i₁).trans e₀) e
  have hsum : (∑ j : Fin q, φ (fun i => E i j)) =
      ∑ j : Fin q, φ (fun i => E' i j) := (hφ E).trans (hφ E').symm
  have hother (j : Fin q) (hj0 : j ≠ i₀) (hj1 : j ≠ i₁) :
      φ (fun i => E i j) = φ (fun i => E' i j) := by
    congr 1
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [E, E', Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  have hold0 : (fun i => E i i₀) = Fin.cons a u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [E] using he₀
    · simpa [E] using he0 j
  have hold1 : (fun i => E i i₁) = Fin.cons b v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [E] using he₁
    · simpa [E] using he1 j
  have hnew0 : (fun i => E' i i₀) = Fin.cons b u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [E'] using he₁
    · simpa [E'] using he0 j
  have hnew1 : (fun i => E' i i₁) = Fin.cons a v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [E'] using he₀
    · simpa [E'] using he1 j
  have htwo := two_terms_eq_of_sum_eq h01
    (fun j => φ (fun i => E i j)) (fun j => φ (fun i => E' i j)) hsum hother
  rw [hold0, hold1, hnew0, hnew1] at htwo
  omega

/-- For `q≥3` any two tuples have a common neighbor.  Thus the adjacent
rectangle identities extend to all rectangles. -/
theorem clique_sum_one_rectangle {n q : ℕ} (hq : 3 ≤ q)
    {φ : (Fin (n+1) → Fin q) → ℕ} (hφ : PermutationCliqueSumOne φ)
    (a b : Fin q) (u v : Fin n → Fin q) :
    φ (Fin.cons a u) + φ (Fin.cons b v) =
      φ (Fin.cons a v) + φ (Fin.cons b u) := by
  by_cases hab : a = b
  · subst b
    omega
  choose w hwu hwv using fun i => Fin.exists_ne_and_ne_of_two_lt (u i) (v i) (by omega)
  have h₁ := clique_sum_one_rectangle_adjacent (by omega) hφ hab
    (fun i => (hwu i).symm)
  have h₂ := clique_sum_one_rectangle_adjacent (by omega) hφ hab
    (fun i => hwv i)
  omega

/-- A zero-one function whose sum on every permutation clique is one depends
on a single coordinate.  The induction uses only rectangular rigidity. -/
theorem clique_sum_one_depends_coordinate {q : ℕ} (hq : 3 ≤ q) :
    ∀ m (φ : (Fin m → Fin q) → ℕ), (∀ x, φ x ≤ 1) →
      PermutationCliqueSumOne φ →
      ∃ i : Fin m, ∃ g : Fin q → ℕ, ∀ x, φ x = g (x i) := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro m
  induction m with
  | zero =>
    intro φ h01 hsum
    let x : Fin 0 → Fin q := Fin.elim0
    have hconst (a : Fin q) :
        (fun i : Fin 0 => (Fin.elim0 i : Equiv.Perm (Fin q)) a) = x :=
      Subsingleton.elim _ _
    have hs := hsum (fun i => Fin.elim0 i)
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.nsmul_eq_mul] at hs
    have hsmall := h01 x
    have hcases : φ x = 0 ∨ φ x = 1 := by omega
    rcases hcases with hz | ho
    · rw [hz] at hs
      omega
    · rw [ho] at hs
      omega
  | succ n ih =>
    intro φ h01 hsum
    rcases zero_one_rectangle (fun a u => φ (Fin.cons a u))
      (fun a u => h01 (Fin.cons a u)) (clique_sum_one_rectangle hq hsum) with
      ⟨g, hg⟩ | ⟨g, hg⟩
    · refine ⟨0, g, ?_⟩
      intro x
      simpa only [Fin.cons_self_tail] using hg (x 0) (Fin.tail x)
    · have hg01 (u : Fin n → Fin q) : g u ≤ 1 := by
        rw [← hg (0 : Fin q) u]
        exact h01 _
      have hgsum : PermutationCliqueSumOne g := by
        intro e
        let E : Fin (n+1) → Equiv.Perm (Fin q) := Fin.cons (Equiv.refl _) e
        have hs := hsum E
        have hrows (a : Fin q) :
            (fun i => E i a) =
              Fin.cons a (fun i => e i a) := by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i
        simpa only [hrows, hg] using hs
      obtain ⟨i, g', hg'⟩ := ih g hg01 hgsum
      refine ⟨i.succ, g', ?_⟩
      intro x
      calc
        φ x = g (Fin.tail x) := by
          simpa only [Fin.cons_self_tail] using hg (x 0) (Fin.tail x)
        _ = g' (x i.succ) := hg' (Fin.tail x)

/-- In fact, the coordinate dependence is the indicator of one symbol in that
coordinate. -/
theorem clique_sum_one_dictator {m q : ℕ} (hq : 3 ≤ q)
    {φ : (Fin m → Fin q) → ℕ} (h01 : ∀ x, φ x ≤ 1)
    (hsum : PermutationCliqueSumOne φ) :
    ∃ i : Fin m, ∃ a : Fin q, ∀ x, φ x = 1 ↔ x i = a := by
  classical
  obtain ⟨i, g, hg⟩ := clique_sum_one_depends_coordinate hq m φ h01 hsum
  have hg01 (a : Fin q) : g a ≤ 1 := by
    simpa only [hg] using h01 (fun _ => a)
  have hgsum : ∑ a : Fin q, g a = 1 := by
    simpa only [Equiv.refl_apply, hg] using hsum (fun _ => Equiv.refl _)
  have hcard : (Finset.univ.filter (fun a : Fin q => g a = 1)).card = 1 := by
    calc
      _ = ∑ a : Fin q, if g a = 1 then 1 else 0 := by
        simp only [Finset.card_filter]
      _ = ∑ a : Fin q, g a := by
        apply Finset.sum_congr rfl
        intro a _
        have hc : g a = 0 ∨ g a = 1 := by have := hg01 a; omega
        rcases hc with hz | ho
        · simp [hz]
        · simp [ho]
      _ = 1 := hgsum
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hiff (b : Fin q) : g b = 1 ↔ b = a := by
    have hmem : b ∈ Finset.univ.filter (fun a : Fin q => g a = 1) ↔ b ∈ ({a} : Finset _) := by
      rw [ha]
    simpa using hmem
  exact ⟨i, a, fun x => by rw [hg, hiff]⟩

/-- The equality case of the Greenwell--Lovász independent-set theorem:
every maximum independent set fixes one coordinate to one symbol. -/
theorem cliqueProduct_eq_fiber_of_card_eq_succ {n q : ℕ} (hq : 3 ≤ q)
    {A : Finset (Fin (n+1) → Fin q)} (hA : CliqueProductIndependent A)
    (hcard : A.card = q^n) :
    ∃ i : Fin (n+1), ∃ a : Fin q, ∀ x, x ∈ A ↔ x i = a := by
  classical
  have : NeZero q := ⟨by omega⟩
  let φ : (Fin (n+1) → Fin q) → ℕ := fun x => if x ∈ A then 1 else 0
  have h01 (x) : φ x ≤ 1 := by dsimp [φ]; split_ifs <;> omega
  have hsum : PermutationCliqueSumOne φ := cliqueProduct_indicator_clique_sum hA hcard
  obtain ⟨i, a, ha⟩ := clique_sum_one_dictator hq h01 hsum
  exact ⟨i, a, fun x => by simpa [φ] using ha x⟩

theorem cliqueProduct_eq_fiber_of_card_eq {m q : ℕ} (hm : 1 ≤ m) (hq : 3 ≤ q)
    {A : Finset (Fin m → Fin q)} (hA : CliqueProductIndependent A)
    (hcard : A.card = q^(m-1)) :
    ∃ i : Fin m, ∃ a : Fin q, ∀ x, x ∈ A ↔ x i = a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact cliqueProduct_eq_fiber_of_card_eq_succ hq hA (by simpa using hcard)

def cliqueFiber {m q : ℕ} (i : Fin m) (a : Fin q) : Finset (Fin m → Fin q) :=
  Finset.univ.filter (fun x => x i = a)

@[simp] theorem mem_cliqueFiber {m q : ℕ} {i : Fin m} {a : Fin q}
    {x : Fin m → Fin q} : x ∈ cliqueFiber i a ↔ x i = a := by
  simp [cliqueFiber]

theorem cliqueFiber_independent {m q : ℕ} (i : Fin m) (a : Fin q) :
    CliqueProductIndependent (cliqueFiber i a) := by
  intro x hx y hy
  exact ⟨i, (mem_cliqueFiber.mp hx).trans (mem_cliqueFiber.mp hy).symm⟩

private def fixedCoordinateEquiv {n q : ℕ} (i : Fin (n+1)) (a : Fin q) :
    {x : Fin (n+1) → Fin q // x i = a} ≃ (Fin n → Fin q) where
  toFun x := i.removeNth x.val
  invFun y := ⟨i.insertNth a y, by simp⟩
  left_inv x := by
    apply Subtype.ext
    change i.insertNth a (i.removeNth x.val) = x.val
    simpa only [x.property] using Fin.insertNth_self_removeNth i x.val
  right_inv y := by simp

theorem cliqueFiber_card_succ {n q : ℕ} (i : Fin (n+1)) (a : Fin q) :
    (cliqueFiber i a).card = q^n := by
  have h := Fintype.card_congr (fixedCoordinateEquiv i a)
  simpa [Fintype.card_subtype, cliqueFiber] using h

theorem cliqueFiber_card {m q : ℕ} (i : Fin m) (a : Fin q) :
    (cliqueFiber i a).card = q^(m-1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by
    have := i.isLt
    omega)
  simpa using cliqueFiber_card_succ i a

/-- The sharp bound and its full equality characterization, in the indexing
used by Theorem 2.4 of the paper. -/
theorem cliqueProduct_card_eq_iff {m q : ℕ} (hm : 1 ≤ m) (hq : 3 ≤ q)
    {A : Finset (Fin m → Fin q)} (hA : CliqueProductIndependent A) :
    A.card = q^(m-1) ↔ ∃ i : Fin m, ∃ a : Fin q, A = cliqueFiber i a := by
  constructor
  · intro hcard
    obtain ⟨i, a, ha⟩ := cliqueProduct_eq_fiber_of_card_eq hm hq hA hcard
    exact ⟨i, a, by ext x; simpa using ha x⟩
  · rintro ⟨i, a, rfl⟩
    exact cliqueFiber_card i a

/-- A proper `q`-coloring of the complete-graph product. -/
def CliqueProductProperColoring {m q : ℕ}
    (c : (Fin m → Fin q) → Fin q) : Prop :=
  ∀ x y, (∀ i, x i ≠ y i) → c x ≠ c y

private theorem properColoring_indicator_clique_sum {m q : ℕ}
    {c : (Fin m → Fin q) → Fin q} (hc : CliqueProductProperColoring c)
    (a : Fin q) :
    PermutationCliqueSumOne (fun x => if c x = a then 1 else 0) := by
  classical
  intro e
  have hinj : Function.Injective (fun b : Fin q => c (fun i => e i b)) := by
    intro b d hbd
    by_contra hne
    exact hc _ _ (fun i => fun he => hne ((e i).injective he)) hbd
  have hsurj := hinj.surjective_of_finite (Equiv.refl (Fin q))
  obtain ⟨b, hb⟩ := hsurj a
  have hiff (d : Fin q) : c (fun i => e i d) = a ↔ d = b := by
    constructor
    · intro hd
      exact hinj (hd.trans hb.symm)
    · rintro rfl
      exact hb
  simp only [hiff]
  simp

/-- The coloring consequence of Greenwell--Lovász: every proper `q`-coloring
of `K_q^m` is a coordinate projection followed by a permutation of the colors. -/
theorem cliqueProduct_coloring_is_projection {m q : ℕ} (hq : 3 ≤ q)
    {c : (Fin m → Fin q) → Fin q} (hc : CliqueProductProperColoring c) :
    ∃ i : Fin m, ∃ σ : Equiv.Perm (Fin q), ∀ x, c x = σ (x i) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hfib (a : Fin q) :
      ∃ i : Fin m, ∃ b : Fin q, ∀ x, c x = a ↔ x i = b := by
    have h01 (x : Fin m → Fin q) : (if c x = a then 1 else 0 : ℕ) ≤ 1 := by
      split_ifs <;> omega
    obtain ⟨i, b, h⟩ := clique_sum_one_dictator hq h01
      (properColoring_indicator_clique_sum hc a)
    exact ⟨i, b, fun x => by simpa using h x⟩
  choose index symbol hclass using hfib
  let i := index (0 : Fin q)
  have hindex (a : Fin q) : index a = i := by
    by_cases ha : a = 0
    · subst a
      rfl
    by_contra hi
    let x : Fin m → Fin q := Function.update (fun _ => symbol 0) (index a) (symbol a)
    have hxa : x (index a) = symbol a := by simp [x]
    have hx0 : x (index 0) = symbol 0 := by
      have hi' : index 0 ≠ index a := Ne.symm hi
      simp [x, hi']
    have hca := (hclass a x).mpr hxa
    have hc0 := (hclass 0 x).mpr hx0
    exact ha (hca.symm.trans hc0)
  let σ : Fin q → Fin q := fun a => c (fun _ => a)
  have hσinj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    exact hc (fun _ => a) (fun _ => b) (fun _ => hne) hab
  let perm : Equiv.Perm (Fin q) := Equiv.ofBijective σ
    ⟨hσinj, hσinj.surjective_of_finite (Equiv.refl (Fin q))⟩
  refine ⟨i, perm, ?_⟩
  intro x
  change c x = c (fun _ => x i)
  have hx := (hclass (c x) x).mp rfl
  rw [hindex] at hx
  have hy : (fun _ : Fin m => x i) (index (c x)) = symbol (c x) := hx
  exact ((hclass (c x) (fun _ => x i)).mpr hy).symm

theorem cliqueProduct_coloring_iff {m q : ℕ} (hq : 3 ≤ q)
    (c : (Fin m → Fin q) → Fin q) :
    CliqueProductProperColoring c ↔
      ∃ i : Fin m, ∃ σ : Equiv.Perm (Fin q), ∀ x, c x = σ (x i) := by
  constructor
  · exact cliqueProduct_coloring_is_projection hq
  · rintro ⟨i, σ, hσ⟩ x y hxy hcolor
    rw [hσ, hσ] at hcolor
    exact hxy i (σ.injective hcolor)

end SingleSpectrum
