/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Lagrangian.Basic

/-! # The first edge deletion that crosses a threshold

This finite induction supplies the precise selection argument used after
Claim 4.3. It applies to any real-valued function on the edge subsets of a
fixed hypergraph, in particular the Lagrangian of the cone over that subset.
-/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- If the empty graph lies below a threshold and every individual deletion
from above the threshold changes the value by at most `ε`, some subgraph
has value in the half-open interval `[t,t+ε)`. -/
theorem exists_subgraph_near_threshold (Q : RGraph r V)
    (f : RGraph r V → ℝ) (t ε : ℝ)
    (hzero : f empty < t) (hstart : t ≤ f Q)
    (hdrop : ∀ R : RGraph r V, R.edges ⊆ Q.edges → t ≤ f R →
      ∀ e ∈ R.edges, f R - f (R.eraseEdge e) ≤ ε) :
    ∃ R : RGraph r V, R.edges ⊆ Q.edges ∧ t ≤ f R ∧ f R < t + ε := by
  generalize hcard : Q.edges.card = n
  induction n using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    have hne : Q.edges.Nonempty := by
      by_contra h
      have he : Q = empty := RGraph.ext (Finset.not_nonempty_iff_eq_empty.mp h)
      rw [he] at hstart
      exact (not_lt_of_ge hstart) hzero
    obtain ⟨e, he⟩ := hne
    by_cases hkeep : t ≤ f (Q.eraseEdge e)
    · have hlt : (Q.eraseEdge e).edges.card < n := by
        rw [eraseEdge_edges, Finset.card_erase_of_mem he, ← hcard]
        exact Nat.sub_lt (Finset.card_pos.mpr ⟨e, he⟩) (by omega)
      have hsub : (Q.eraseEdge e).edges ⊆ Q.edges := Finset.erase_subset _ _
      obtain ⟨R, hR, hRt, hRε⟩ := ih _ hlt (Q.eraseEdge e) hkeep
        (fun R hR hRt e he => hdrop R (hR.trans hsub) hRt e he) rfl
      exact ⟨R, hR.trans hsub, hRt, hRε⟩
    · refine ⟨Q, le_rfl, hstart, ?_⟩
      have hh := hdrop Q le_rfl hstart e he
      exact (sub_le_iff_le_add.mp hh).trans_lt (by linarith)

end SingleSpectrum.RGraph
