/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.Permutations

/-! # Exact ten-bit specialization of the root normalization action -/

@[expose] public section

namespace SingleSpectrum.C5Certificate

def rootPullFive (a : BitVec 10) (p : Fin 120) : BitVec 10 :=
  bitsOfFn (fun j => a.getLsbD (rootEdgeIndex p j))

theorem rootFive_pullSix_joinSix_fast (a b : BitVec 10) (p : Fin 120) :
    rootFive (pullSix (joinSix a b) (rootPermutation p)) = rootPullFive a p := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  have h (j : Fin 10) :
      (rootFive (pullSix (joinSix a b) (rootPermutation p))).getLsbD j =
        (rootPullFive a p).getLsbD j := by
    simp only [rootFive, pullSix, rootPullFive, getLsbD_bitsOfFn, root_edge_index,
      joinSix, split_root_index, Sum.elim_inl]
  exact h ⟨i, hi⟩

end SingleSpectrum.C5Certificate
