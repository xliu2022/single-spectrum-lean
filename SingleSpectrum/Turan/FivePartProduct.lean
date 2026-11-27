/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.FivePartClass
public import SingleSpectrum.Turan.Classes

/-!
# Finite-product exclusion for the five-part avoidance class

The proof uses actual minimal optimal supports, the proved Lemma 5.3, and
the proved arbitrary finite-product coloring theorem. The numerical bound
on the tight-five-cycle Turán density remains an explicit parameter; its
independent finite certificate is supplied by `Certificate.C5.CertifiedDensity`
in `Construction.Main`.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {U : Fin 5 → Type*} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
  (F : ∀ j, RGraph 3 (U j))

omit [∀ j, Fintype (U j)] in
theorem not_fivePartAvoiding_pi_of_lagrangian_gt
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ))
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph 3 (V i))
    (hH : ∀ i, fivePart (fun j => (F j).turanDensity) < (H i).lagrangian) :
    ¬ FivePartAvoiding F (pi H) := by
  classical
  let d := fivePart (fun j => (F j).turanDensity)
  have hd : (12 / 25 : ℝ) ≤ d := fivePart_ge_twelve_twentyfifths
    (fun j => (F j).turanDensity_nonneg)
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hlarge (i : ι) : tightFiveCycle.turanDensity < (H i).lagrangian :=
    hC.trans_le hd |>.trans (hH i)
  have hnonempty (i : ι) : Nonempty (V i) := by
    cases isEmpty_or_nonempty (V i) with
    | inl hempty =>
      have h := hH i
      rw [lagrangian_of_isEmpty] at h
      exact (not_lt_of_ge hd0.le h).elim
    | inr h => exact h
  let : ∀ i, Nonempty (V i) := hnonempty
  choose x hx using fun i => (H i).exists_minimal_optimal
  let K := fun i => (H i).restrict (weightSupport (x i))
  have hlag (i : ι) : (K i).lagrangian = (H i).lagrangian := (hx i).restrict_lagrangian
  have hedges (i : ι) : (K i).edges.Nonempty :=
    edges_nonempty_of_lagrangian_pos _ (by rw [hlag]; exact hd0.trans (hH i))
  let lift : Hom (pi K) (pi H) := piLift (fun i =>
    ((H i).restrictEmbedding (weightSupport (x i))).toHom.comp (piProjection K i))
  intro hclass
  obtain ⟨c,hc⟩ := hclass.inverse_hom F lift
  obtain ⟨i,g,hg⟩ := legal_finite_minimal_support_product_depends_on_one_coordinate
    H x hx hlarge hc.1
  have hglegal : (K i).LegalColoring g := legal_pi_factor K hedges hc.1 i hg
  have hgavoid : ∀ j, ¬ ∃ φ : Hom (F j) (K i), ∀ v, g (φ v) = j := by
    intro j hj
    obtain ⟨φ,hφ⟩ := hj
    have hmaps (k : ι) : Nonempty (Hom (F j) (K k)) := by
      by_contra hno
      have hbound := lagrangian_le_turanDensity_of_noHom hno
      have hjd := le_fivePart (fun j => (F j).turanDensity) j
      have hk := hH k
      rw [hlag] at hbound
      linarith
    let maps : ∀ k, Hom (F j) (K k) :=
      Function.update (fun k => Classical.choice (hmaps k)) i φ
    let ψ : Hom (F j) (pi K) := piLift maps
    apply hc.2 j
    refine ⟨ψ,?_⟩
    intro v
    calc
      c (ψ v) = g ((ψ v) i) := hg _
      _ = g (φ v) := by simp [ψ,maps]
      _ = j := hφ v
  have hbound := (show FivePartAvoiding F (K i) from ⟨g,hglegal,hgavoid⟩).lagrangian_le_fivePart F
  rw [hlag] at hbound
  exact (not_lt_of_ge hbound) (hH i)

end SingleSpectrum.RGraph

namespace SingleSpectrum

open RGraph

variable {U : Fin 5 → Type} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
  (F : ∀ j, RGraph 3 (U j))

omit [∀ j, Fintype (U j)] in
theorem fivePartAvoiding_homClosed : HomClosed (FivePartAvoiding F) := by
  intro V W _ _ _ _ H T φ hT
  exact hT.inverse_hom F φ

omit [∀ j, Fintype (U j)] in
theorem fivePartAvoiding_highProductExclusion
    (hC : tightFiveCycle.turanDensity < (12 / 25 : ℝ)) :
    HighProductExclusion (FivePartAvoiding F) (fivePart (fun j => (F j).turanDensity)) := by
  intro ι _ _ _ V _ _ H hH
  exact not_fivePartAvoiding_pi_of_lagrangian_gt F hC H hH

end SingleSpectrum
