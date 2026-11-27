/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.TriangleKernel

/-! # Conditional drift of the actual uniform triangle choice -/

@[expose] public section

namespace SingleSpectrum

open RGraph
open scoped BigOperators

noncomputable def triangleDeletionSum {N : ℕ} (P : RGraph 3 (Fin N)) (u v : Fin N) : ℝ :=
  ∑ w ∈ P.unusedPairs.commonNeighbors u v,
    ((P.unusedPairs.commonNeighborCount u w : ℝ)+P.unusedPairs.commonNeighborCount v w-
      (if P.unusedPairs.Adj u v then 1 else 0))

theorem triangleDeletionSum_bounds {N : ℕ} (P : RGraph 3 (Fin N)) (u v : Fin N)
    {a E : ℝ} (herrors : ∀ x y : Fin N, x ≠ y →
      |(P.unusedPairs.commonNeighborCount x y : ℝ)-a| ≤ E) :
    (P.unusedPairs.commonNeighborCount u v : ℝ)*(2*a-2*E-1) ≤ triangleDeletionSum P u v ∧
      triangleDeletionSum P u v ≤ (P.unusedPairs.commonNeighborCount u v : ℝ)*(2*a+2*E) := by
  classical
  have hpoint (w : Fin N) (hw : w ∈ P.unusedPairs.commonNeighbors u v) :
      2*a-2*E-1 ≤ (P.unusedPairs.commonNeighborCount u w : ℝ)+
        P.unusedPairs.commonNeighborCount v w-(if P.unusedPairs.Adj u v then 1 else 0) ∧
      (P.unusedPairs.commonNeighborCount u w : ℝ)+P.unusedPairs.commonNeighborCount v w-
        (if P.unusedPairs.Adj u v then 1 else 0) ≤ 2*a+2*E := by
    obtain ⟨huw,hvw⟩ := RGraph.mem_commonNeighbors.mp hw
    have hu := abs_le.mp (herrors u w huw.ne)
    have hv := abs_le.mp (herrors v w hvw.ne)
    by_cases huv : P.unusedPairs.Adj u v <;> simp only [huv,ite_true,ite_false] <;>
      constructor <;> linarith
  constructor
  · calc
      _ = ∑ _w ∈ P.unusedPairs.commonNeighbors u v, (2*a-2*E-1) := by
        simp only [Finset.sum_const,nsmul_eq_mul,RGraph.commonNeighborCount]
      _ ≤ _ := Finset.sum_le_sum (fun w hw => (hpoint w hw).1)
  · calc
      _ ≤ ∑ _w ∈ P.unusedPairs.commonNeighbors u v, (2*a+2*E) :=
        Finset.sum_le_sum (fun w hw => (hpoint w hw).2)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,RGraph.commonNeighborCount]

theorem triangleKernel_mean_increment {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hne : P.availableTriples.edges.Nonempty)
    {u v : Fin N} (huv : u ≠ v) :
    (triangleKernel t P).expect (fun Q => triangleObservable u v Q-triangleObservable u v P)=
      -triangleDeletionSum P u v/(P.availableTriples.edges.card : ℝ) := by
  classical
  rw [triangleKernel_of_good hP hne,FiniteLaw.map_expect,FiniteLaw.uniformOn_expect]
  congr 1
  calc
    _ = -∑ e ∈ P.unusedPairs.triangles.edges,
        ((P.unusedPairs.commonNeighborCount u v : ℝ)-
          (P.unusedPairs.removeTriangle e).commonNeighborCount u v) := by
      rw [← RGraph.availableTriples_eq_triangles_unusedPairs,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e he
      have heP := RGraph.mem_availableTriples.mp he
      rw [insertTripleIfAvailable_eq P e heP,triangleObservable_insert]
      dsimp only [triangleObservable]
      ring
    _ = _ := by
      rw [P.unusedPairs.sum_commonNeighborCount_drop huv]
      rfl

/-- The conditional mean and the deterministic target differ by a
Lipschitz multiple of the current maximum coordinate error. -/
theorem triangleKernel_drift_bound {N t : ℕ} {P : RGraph 3 (Fin N)}
    (hP : TriangleStateGood t P) (hN : 10000 ≤ N) (ht : t ≤ triangleRemovalSteps N)
    {u v : Fin N} (huv : u ≠ v) {E : ℝ} (hE : 0 ≤ E ∧ E ≤ (N : ℝ)/100000000)
    (herrors : ∀ x y : Fin N, x ≠ y →
      |(P.unusedPairs.commonNeighborCount x y : ℝ)-
        (N : ℝ)*(triangleRemovalDensity N t)^2| ≤ E) :
    |(triangleKernel t P).expect (triangleObservable u v)-triangleObservable u v P-
      ((N : ℝ)*(triangleRemovalDensity N (t+1))^2-
        (N : ℝ)*(triangleRemovalDensity N t)^2)| ≤
      1000000000*(E+1)/(N : ℝ)^2 := by
  have hNpos : 0 < N := by omega
  have hp := triangleRemovalDensity_bounds hNpos ht
  have hne := hP.available_nonempty hN hp
  have hm : (N : ℝ)*(triangleRemovalDensity N t)^2-E ≤
      (P.unusedPairs.commonNeighborCount u v : ℝ) ∧
      (P.unusedPairs.commonNeighborCount u v : ℝ) ≤
        (N : ℝ)*(triangleRemovalDensity N t)^2+E := by
    have h := abs_le.mp (herrors u v huv)
    constructor <;> linarith
  have hq : (P.unusedPairs.edges.card : ℝ)*((N : ℝ)*(triangleRemovalDensity N t)^2-E) ≤
      3*(P.unusedPairs.triangles.edges.card : ℝ) ∧
      3*(P.unusedPairs.triangles.edges.card : ℝ) ≤
        (P.unusedPairs.edges.card : ℝ)*((N : ℝ)*(triangleRemovalDensity N t)^2+E) := by
    constructor
    · apply P.unusedPairs.card_triangles_lower_of_commonNeighborCount
      intro x y hxy
      have h := (abs_le.mp (herrors x y hxy)).1
      linarith
    · apply P.unusedPairs.card_triangles_upper_of_commonNeighborCount
      intro x y hxy
      have h := (abs_le.mp (herrors x y hxy)).2
      linarith
  have hscalar := triangle_removal_drift_estimate (s := triangleDeletionSum P u v)
    (by exact_mod_cast hN) hp hE (hP.edge_count hNpos) hm hq
    (by simpa only [mul_assoc] using triangleDeletionSum_bounds P u v herrors)
  have hmean := triangleKernel_mean_increment hP hne huv
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at hmean
  rw [RGraph.availableTriples_eq_triangles_unusedPairs] at hmean
  have htarget := triangleRemovalDensity_target_decrement (t := t) hNpos
  calc
    _ = |triangleDeletionSum P u v/(P.unusedPairs.triangles.edges.card : ℝ)-
        (12*triangleRemovalDensity N t/(N : ℝ)-36/(N : ℝ)^3)| := by
      rw [hmean]
      have heq : (N : ℝ)*(triangleRemovalDensity N (t+1))^2-
          (N : ℝ)*(triangleRemovalDensity N t)^2=
          -(12*triangleRemovalDensity N t/(N : ℝ)-36/(N : ℝ)^3) := by linarith
      rw [heq]
      calc
        _ = |-(triangleDeletionSum P u v/(P.unusedPairs.triangles.edges.card : ℝ)-
            (12*triangleRemovalDensity N t/(N : ℝ)-36/(N : ℝ)^3))| := by congr 1; ring
        _ = _ := abs_neg _
    _ ≤ _ := hscalar

end SingleSpectrum
