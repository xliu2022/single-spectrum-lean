/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.ReinforcedColumnReduction
public import SingleSpectrum.Hypergraph.GeneralProductShadow

/-!
# Finite-product exclusion in higher uniformity

This is Proposition 7.5. Every original factor is first replaced by an actual
minimal optimal support. Lemma 7.3 then controls its legal colorings. In the
surjective-column case Lemma 7.4 identifies one coordinate; otherwise the
proved recoloring of Claim 7.6 removes a factor. Suspension avoidance is
removed using the proved product-removal theorem.

The numerical assumption is exactly `π(F) < crossingDensity (k+3)`; neither
the class conclusion nor any coloring classification is an input to the
final theorem.
-/

@[expose] public section

namespace SingleSpectrum

open RGraph

variable {W : Type} [DecidableEq W] (F : RGraph 3 W) (k : ℕ)

theorem ReinforcedAvoiding.lagrangian_le_transferMap
    {V : Type} [Fintype V] [DecidableEq V] {H : RGraph (k+3) V}
    (hH : ReinforcedAvoiding F k ((k+3)*(k+2)) H) :
    H.lagrangian ≤ transferMap (k+3) F.turanDensity := by
  simpa only [transferMap, show (k+3)-1 = k+2 by omega,
    show (k+3)-3 = k by omega] using hH.lagrangian_le F k ((k+3)*(k+2))

/-- The induction behind Proposition 7.5, with its already-proved coloring
property made explicit so that it applies to the restricted supports. -/
theorem not_reinforcedAvoiding_fin_pi_of_color_count (hk : 1 ≤ k)
    (hF : F.edges.Nonempty) (ha : F.turanDensity < crossingDensity (k+3))
    {m : ℕ} {V : Fin (m+1) → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (k+3) (V i))
    (hcover : ∀ i, (H i).TwoCovered)
    (hno : ∀ i, (H i).NoIsolatedVertices)
    (hcolors : ∀ i, ∀ c : V i → Fin ((k+3)*(k+2)+1),
      (H i).LegalColoring c → (∀ u v, c u = c v) ∨ Function.Surjective c)
    (hlarge : ∀ i, transferMap (k+3) F.turanDensity < (H i).lagrangian) :
    ¬ ReinforcedAvoiding F k ((k+3)*(k+2)) (pi H) := by
  classical
  have hd : crossingDensity (k+3) ≤ transferMap (k+3) F.turanDensity :=
    crossingDensity_le_transferMap _ F.turanDensity_nonneg
  have hd0 : 0 < transferMap (k+3) F.turanDensity :=
    (by norm_num : (0:ℝ) < 1/2).trans ((crossingDensity_gt_half _).trans_le hd)
  induction m with
  | zero =>
    intro hclass
    have hsingle := hclass.inverse_hom F k _ (singletonPiHom H)
    exact (not_lt_of_ge (hsingle.lagrangian_le_transferMap F k)) (hlarge 0)
  | succ m ih =>
    let H' := fun j : Fin (m+1) => H ((0 : Fin (m+2)).succAbove j)
    have hlarge' (i : Fin (m+2)) : max (1/2) F.turanDensity < (H i).lagrangian := by
      apply max_lt
      · exact ((crossingDensity_gt_half _).trans_le hd).trans (hlarge i)
      · exact (ha.trans_le hd).trans (hlarge i)
    have hnonempty : Nonempty (V 0) := by
      cases isEmpty_or_nonempty (V 0) with
      | inl hempty =>
        have h := hd0.trans (hlarge 0)
        rw [lagrangian_of_isEmpty] at h
        exact (lt_irrefl 0 h).elim
      | inr h => exact h
    let : Nonempty (V 0) := hnonempty
    have hedges (j : Fin (m+1)) : (H' j).edges.Nonempty :=
      edges_nonempty_of_lagrangian_pos _ (hd0.trans (hlarge _))
    have hYedges := pi_edges_nonempty H' hedges
    have hYconnected := pi_shadowConnected_uniform (by omega) H'
      (fun j => hcover _) hedges
    intro hclass
    obtain ⟨f,hf⟩ := hclass.inverse_hom F k _ (piInsertHom H 0)
    by_cases hsurj : ∃ y, Function.Surjective (fun x => f (x,y))
    · obtain ⟨y₀,hy₀⟩ := hsurj
      have hform := legal_prod_depends_on_first_coordinate_of_surjective_column
        (by omega) hf.1 (hcover 0) hYconnected y₀ hy₀
      have hfactor := hf.factor_left_of_depends F k _ hYedges hform (by
        intro A _ _ Z hZ
        exact hZ.remove_pi_factors F k H' (fun j => hcover _) (fun j => hlarge' _) hF)
      have hbound := (show ReinforcedAvoiding F k ((k+3)*(k+2)) (H 0) from
        ⟨fun x => f (x,y₀),hfactor⟩).lagrangian_le_transferMap F k
      exact (not_lt_of_ge hbound) (hlarge 0)
    · have hcolumns : ∀ y, ¬ ColumnConstant f y →
          ¬ (H 0).LegalColoring (fun x => f (x,y)) := by
        intro y hnonconstant hlegal
        rcases hcolors 0 (fun x => f (x,y)) hlegal with hconstant | hsurjective
        · exact hnonconstant hconstant
        · exact hsurj ⟨y,hsurjective⟩
      have htail := hf.reduce_columns F k _ hk hF (hcover 0) (hno 0) (hlarge' 0) hcolumns
      exact ih H' (fun j => hcover _) (fun j => hno _) (fun j => hcolors _)
        (fun j => hlarge _) htail

theorem not_reinforcedAvoiding_pi_of_color_count (hk : 1 ≤ k)
    (hF : F.edges.Nonempty) (ha : F.turanDensity < crossingDensity (k+3))
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (k+3) (V i))
    (hcover : ∀ i, (H i).TwoCovered)
    (hno : ∀ i, (H i).NoIsolatedVertices)
    (hcolors : ∀ i, ∀ c : V i → Fin ((k+3)*(k+2)+1),
      (H i).LegalColoring c → (∀ u v, c u = c v) ∨ Function.Surjective c)
    (hlarge : ∀ i, transferMap (k+3) F.turanDensity < (H i).lagrangian) :
    ¬ ReinforcedAvoiding F k ((k+3)*(k+2)) (pi H) := by
  classical
  let m := Fintype.card ι - 1
  have hm : Fintype.card ι = m+1 := by
    dsimp [m]
    exact (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : Fin (m+1) ≃ ι := (finCongr hm.symm).trans (Fintype.equivFin ι).symm
  intro hclass
  have hclass' := hclass.inverse_hom F k _ (piReindexHom H e)
  exact not_reinforcedAvoiding_fin_pi_of_color_count F k hk hF ha
    (fun j => H (e j)) (fun j => hcover _) (fun j => hno _) (fun j => hcolors _)
    (fun j => hlarge _) hclass'

/-- Proposition 7.5 for the actual original factors. The optimal supports
and the color-count property are constructed in the proof. -/
theorem not_reinforcedAvoiding_pi_of_lagrangian_gt (hk : 1 ≤ k)
    (hF : F.edges.Nonempty) (ha : F.turanDensity < crossingDensity (k+3))
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (H : ∀ i, RGraph (k+3) (V i))
    (hlarge : ∀ i, transferMap (k+3) F.turanDensity < (H i).lagrangian) :
    ¬ ReinforcedAvoiding F k ((k+3)*(k+2)) (pi H) := by
  classical
  have hd : crossingDensity (k+3) ≤ transferMap (k+3) F.turanDensity :=
    crossingDensity_le_transferMap _ F.turanDensity_nonneg
  have hd0 : 0 < transferMap (k+3) F.turanDensity :=
    (by norm_num : (0:ℝ) < 1/2).trans ((crossingDensity_gt_half _).trans_le hd)
  have hpos (i : ι) : 0 < (H i).lagrangian := hd0.trans (hlarge i)
  have hnonempty (i : ι) : Nonempty (V i) := by
    cases isEmpty_or_nonempty (V i) with
    | inl hempty =>
      have h := hpos i
      rw [lagrangian_of_isEmpty] at h
      exact (lt_irrefl 0 h).elim
    | inr h => exact h
  let : ∀ i, Nonempty (V i) := hnonempty
  choose x hx using fun i => (H i).exists_minimal_optimal
  let K := fun i => (H i).restrict (weightSupport (x i))
  have hlag (i : ι) : (K i).lagrangian = (H i).lagrangian := (hx i).restrict_lagrangian
  have hcover (i : ι) : (K i).TwoCovered := (hx i).restrict_twoCovered
  have hno (i : ι) : (K i).NoIsolatedVertices :=
    (hx i).restrict_noIsolatedVertices (by omega) (hpos i)
  have hcolors (i : ι) : ∀ c : weightSupport (x i) → Fin ((k+3)*(k+2)+1),
      (K i).LegalColoring c → (∀ u v, c u = c v) ∨ Function.Surjective c := by
    have hcount : ∀ c : weightSupport (x i) → Fin ((k+3)*((k+3)-1)+1),
        (K i).LegalColoring c → (∀ u v, c u = c v) ∨ Function.Surjective c := by
      intro c hc
      exact (hx i).restrict_legalColoring_constant_or_surjective (by omega)
        (hd.trans_lt (hlarge i)) hc
    have hq : (k+3)-1 = k+2 := by omega
    rw [hq] at hcount
    exact hcount
  have hlargeK (i : ι) : transferMap (k+3) F.turanDensity < (K i).lagrangian := by
    rw [hlag]
    exact hlarge i
  let lift : Hom (pi K) (pi H) := piLift (fun i =>
    ((H i).restrictEmbedding (weightSupport (x i))).toHom.comp (piProjection K i))
  intro hclass
  exact not_reinforcedAvoiding_pi_of_color_count F k hk hF ha K hcover hno hcolors hlargeK
    (hclass.inverse_hom F k _ lift)

/-- The arbitrary finite nonempty index interface expected by the general
single-forbidden-density criterion. -/
theorem reinforcedAvoiding_highProductExclusion (hk : 1 ≤ k)
    (hF : F.edges.Nonempty) (ha : F.turanDensity < crossingDensity (k+3)) :
    HighProductExclusion (ReinforcedAvoiding F k ((k+3)*(k+2)))
      (transferMap (k+3) F.turanDensity) := by
  intro ι _ _ _ V _ _ H hH
  exact not_reinforcedAvoiding_pi_of_lagrangian_gt F k hk hF ha H hH

end SingleSpectrum
