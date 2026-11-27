/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.BWitnessBounds
public import SingleSpectrum.Lagrangian.Restriction

/-! # The four-ninths Lagrangian bound for `B`-free triple systems

An optimum is restricted to its positive support, making all weighted link
values exactly equal by stationarity. The weighted witness contradiction
then proves the upper bound without supersaturation or an external theorem.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem lagrangian_le_four_ninths_of_no_fourEdgeB {H : RGraph 3 V}
    (hB : ¬ Nonempty (Hom fourEdgeB H)) : H.lagrangian ≤ 4 / 9 := by
  classical
  cases isEmpty_or_nonempty V
  · rw [lagrangian_of_isEmpty]
    norm_num
  · by_contra hn
    have hlarge : 4 / 9 < H.lagrangian := lt_of_not_ge hn
    obtain ⟨x, hx⟩ := H.exists_minimal_optimal
    let K := H.restrict (weightSupport x)
    let y := restrictProbability x
    have hy : K.IsOptimal y := by
      refine ⟨restrictProbability_mem_simplex hx.1.1, ?_⟩
      change (H.restrict (weightSupport x)).polynomial (restrictProbability x) =
        (H.restrict (weightSupport x)).lagrangian
      rw [polynomial_restrictProbability H hx.1.1, hx.1.2, hx.restrict_lagrangian]
    have hK : ¬ Nonempty (Hom fourEdgeB K) := by
      rintro ⟨f⟩
      exact hB ⟨(H.restrictEmbedding (weightSupport x)).toHom.comp f⟩
    have hlargeK : 4 / 9 < K.lagrangian := by
      change 4 / 9 < (H.restrict (weightSupport x)).lagrangian
      rwa [hx.restrict_lagrangian]
    exact not_stationary_above_four_ninths_of_no_fourEdgeB hK hy.1 hlargeK
      (fun v => hy.linkBetween_univ_eq_lagrangian (restrictProbability_pos x v))

theorem polynomial_le_four_ninths_of_no_fourEdgeB {H : RGraph 3 V}
    (hB : ¬ Nonempty (Hom fourEdgeB H)) {x : V → ℝ}
    (hx : x ∈ probabilitySimplex V) : H.polynomial x ≤ 4 / 9 :=
  (H.polynomial_le_lagrangian hx).trans (lagrangian_le_four_ninths_of_no_fourEdgeB hB)

end SingleSpectrum.RGraph
