/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Construction.SpreadRepair
public import SingleSpectrum.Construction.SparsePadding

/-!
# The full Steiner-distribution route to Lemma 4.1

This implication retains the precise Jain--Pham spread existence statement
as an explicit input. All sampling, repair, order adjustment, and eventual
quantifiers between that input and `SparseBaseExistence` are proved here.
The separate partial-system route does not need this congruence adjustment.
-/

@[expose] public section

namespace SingleSpectrum

open Filter

theorem sparseBaseExistence_of_spreadSTS
    (hspread : SpreadSTSExistence) : SparseBaseExistence := by
  obtain ⟨K,hK,N₀,hD⟩ := hspread
  obtain ⟨L,hL⟩ := exists_nat_gt (128*(K^2+localRecordConstant (2*K)))
  obtain ⟨hδ0,hδ1,_,_⟩ := mediumSparsityDelta_properties (show 0 < 2*K by positivity)
  refine ⟨mediumSparsityDelta (2*K)/2,by positivity,by linarith,?_⟩
  apply eventually_atTop.mpr
  refine ⟨max (N₀+3) (max 512 (L+3)),?_⟩
  intro n hn
  obtain ⟨N,hNn,hnN,hmod⟩ := exists_admissible_core (show 3 ≤ n+1 by omega)
  obtain ⟨D⟩ := hD N (by omega) hmod
  have hlarge : 128*(K^2+localRecordConstant (2*K)) < (N : ℝ) := by
    have hLN : (L : ℝ) ≤ N := by exact_mod_cast (show L ≤ N by omega)
    exact hL.trans_le hLN
  obtain ⟨Q,hlocal,hmedium,hedges⟩ := D.exists_sparse_repair hK (by omega) hlarge
  exact exists_sparseBaseWitness_of_padding hδ0 hNn hnN (by omega) hlocal hmedium hedges

end SingleSpectrum
