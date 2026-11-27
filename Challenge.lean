module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Intervals in the closure of the single-hypergraph Turán spectrum

Theorem 1.1 of Wanfang Chen and Xizhi Liu concerns the ordinary Turán
densities of individual finite forbidden hypergraphs. For each uniformity
at least three, their closure in the real line contains a closed interval
of positive length.
-/

@[expose] public section

namespace SingleSpectrum

open Filter Set Topology

/-- The maximum number of edges in a simple `r`-uniform hypergraph on
`Fin n` avoiding the hypergraph with edges `F` on `Fin m`. A copy is
injective on all vertices and takes edges to edges. -/
noncomputable def extremalEdgeCount {m : ℕ} (r : ℕ)
    (F : Finset (Finset (Fin m))) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = r) ∧
    (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ e ∈ F, e.image f ∈ G) ∧
    G.card = k}

/-- For each uniformity at least three, a nondegenerate closed interval
lies in the closure of the set of limits of normalized extremal numbers.
Each limit comes from one fixed finite forbidden hypergraph with an edge. -/
theorem interval_in_closure_of_single_turan_densities :
    ∀ r : ℕ, 3 ≤ r → ∃ a b : ℝ, a < b ∧
      Icc a b ⊆ closure {x : ℝ | ∃ m : ℕ, ∃ F : Finset (Finset (Fin m)),
        (∀ e ∈ F, e.card = r) ∧ F.Nonempty ∧
        Tendsto (fun n : ℕ => (extremalEdgeCount r F n : ℝ) / (n.choose r : ℝ))
          atTop (𝓝 x)} := by
  sorry

end SingleSpectrum
