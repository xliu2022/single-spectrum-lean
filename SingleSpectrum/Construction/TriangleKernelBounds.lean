/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleKernel

/-! # Rare-change and specified-triple bounds for the actual finite kernel -/

@[expose] public section

namespace SingleSpectrum

open RGraph

private theorem triangle_uniform_support {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {s : Finset Ω} {hs : s.Nonempty} {a : Ω}
    (ha : (FiniteLaw.uniformOn s hs).weight a ≠ 0) : a ∈ s := by
  by_contra h
  exact ha (by simp [FiniteLaw.uniformOn,h])

theorem triangleKernel_rare_probability {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hne : P.availableTriples.edges.Nonempty) (u v : Fin N) :
    (triangleKernel t P).event (fun Q => triangleObservable u v Q-triangleObservable u v P ≠ 0)=
      ((P.unusedPairs.affectedTriangles u v).card : ℝ)/(P.availableTriples.edges.card : ℝ) := by
  classical
  rw [triangleKernel_of_good hP hne,FiniteLaw.map_event]
  have heq : (FiniteLaw.uniformOn P.availableTriples.edges hne).event
      (fun e => triangleObservable u v (insertTripleIfAvailable P e)-triangleObservable u v P ≠ 0)=
      (FiniteLaw.uniformOn P.availableTriples.edges hne).event
      (fun e => (P.unusedPairs.removeTriangle e).commonNeighborCount u v ≠
        P.unusedPairs.commonNeighborCount u v) := by
    apply FiniteLaw.event_congr_of_support
    intro e he
    have heP := RGraph.mem_availableTriples.mp (triangle_uniform_support he)
    rw [insertTripleIfAvailable_eq P e heP,triangleObservable_insert]
    simp only [triangleObservable,sub_ne_zero,ne_eq,Nat.cast_inj]
  rw [heq,FiniteLaw.uniformOn_event]
  congr 1
  rw [RGraph.availableTriples_eq_triangles_unusedPairs]
  rfl

theorem triangleKernel_rare_bound {N t : ℕ} (hN : 10000 ≤ N)
    (hp : (1:ℝ)/100 ≤ triangleRemovalDensity N t ∧ triangleRemovalDensity N t ≤ 1)
    (P : RGraph 3 (Fin N)) (u v : Fin N) :
    (triangleKernel t P).event (fun Q => triangleObservable u v Q-triangleObservable u v P ≠ 0) ≤
      100000000/(N : ℝ) := by
  classical
  by_cases hP : TriangleStateGood t P
  · have hne := hP.available_nonempty hN hp
    rw [triangleKernel_rare_probability hP hne]
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hQ : (0:ℝ) < P.availableTriples.edges.card := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hc : ((P.unusedPairs.affectedTriangles u v).card : ℝ) ≤ (N : ℝ)^2 := by
      have hcard := P.unusedPairs.affectedTriangles_card_le_sq u v
      simp only [Fintype.card_fin] at hcard
      exact_mod_cast hcard
    apply (div_le_div_of_nonneg_right hc hQ.le).trans
    apply (div_le_div_iff₀ hQ hN').mpr
    have hq := hP.triangle_count_lower hN hp
    nlinarith
  · rw [triangleKernel_of_not_good hP,← FiniteLaw.expect_indicator]
    simp only [FiniteLaw.pointMass_expect,sub_self,ne_eq,not_true_eq_false,ite_false]
    positivity

theorem triangleKernel_specified_new_edge {N t : ℕ} (hN : 10000 ≤ N)
    (hp : (1:ℝ)/100 ≤ triangleRemovalDensity N t ∧ triangleRemovalDensity N t ≤ 1)
    (P : RGraph 3 (Fin N)) (e : Finset (Fin N)) (he : e ∉ P.edges) :
    (triangleKernel t P).event (fun Q => e ∈ Q.edges) ≤ 100000000/(N : ℝ)^3 := by
  classical
  by_cases hP : TriangleStateGood t P
  · have hne := hP.available_nonempty hN hp
    rw [triangleKernel_of_good hP hne,FiniteLaw.map_event]
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hQ : (0:ℝ) < P.availableTriples.edges.card := by
      exact_mod_cast Finset.card_pos.mpr hne
    calc
      _ ≤ (FiniteLaw.uniformOn P.availableTriples.edges hne).event (fun a => a=e) := by
        apply FiniteLaw.event_mono_of_support
        intro a ha hmem
        have haP := RGraph.mem_availableTriples.mp (triangle_uniform_support ha)
        rw [insertTripleIfAvailable_eq P a haP,RGraph.insertAvailableTriple_edges] at hmem
        rcases Finset.mem_insert.mp hmem with heq | hold
        · exact heq.symm
        · exact (he hold).elim
      _ ≤ 1/(P.availableTriples.edges.card : ℝ) := by
        rw [FiniteLaw.uniformOn_event]
        apply div_le_div_of_nonneg_right _ hQ.le
        have hc : (P.availableTriples.edges.filter (fun a => a=e)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hb
          exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        exact_mod_cast hc
      _ ≤ 100000000/(N : ℝ)^3 := by
        apply (div_le_div_iff₀ hQ (pow_pos hN' 3)).mpr
        have hq := hP.triangle_count_lower hN hp
        nlinarith
  · rw [triangleKernel_of_not_good hP,← FiniteLaw.expect_indicator]
    simp only [FiniteLaw.pointMass_expect,he,ite_false]
    positivity

end SingleSpectrum
