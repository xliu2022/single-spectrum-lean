module

public import SingleSpectrum.Construction.Main
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # The interval theorem in terms of ordinary extremal numbers -/

@[expose] public section

namespace SingleSpectrum

open Filter Set Topology

/-- The largest edge count of a labelled uniform host avoiding an injective
copy of the forbidden edge set. -/
noncomputable def extremalEdgeCount {m : ℕ} (r : ℕ)
    (F : Finset (Finset (Fin m))) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = r) ∧
    (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ e ∈ F, e.image f ∈ G) ∧
    G.card = k}

private theorem free_iff_no_copy {r m n : ℕ}
    (F : RGraph r (Fin m)) (G : RGraph r (Fin n)) :
    F.Free G ↔ ¬ ∃ f : Fin m → Fin n,
      Function.Injective f ∧ ∀ e ∈ F.edges, e.image f ∈ G.edges := by
  constructor
  · intro h ⟨f, hf, he⟩
    exact h ⟨{ toFun := f, map_edge := he, injective := hf }⟩
  · intro h ⟨f⟩
    exact h ⟨f.toHom.toFun, f.injective, f.map_edge⟩

private theorem extremalEdgeCount_eq {r m : ℕ} (F : RGraph r (Fin m)) (n : ℕ) :
    extremalEdgeCount r F.edges n = F.extremalNumber n := by
  unfold extremalEdgeCount RGraph.extremalNumber RGraph.feasibleEdgeCounts
  apply congrArg (sSup : Set ℕ → ℕ)
  ext k
  constructor
  · rintro ⟨E, hE, hfree, hk⟩
    let G : RGraph r (Fin n) := ⟨E, hE⟩
    exact ⟨G, (free_iff_no_copy F G).2 hfree, hk⟩
  · rintro ⟨G, hfree, hk⟩
    exact ⟨G.edges, G.uniform, (free_iff_no_copy F G).1 hfree, hk⟩

/-- Chen and Liu's Theorem 1.1 with the density of each forbidden graph
expressed as the limit of its normalized extremal numbers. -/
theorem interval_in_closure_of_single_turan_densities :
    ∀ r : ℕ, 3 ≤ r → ∃ a b : ℝ, a < b ∧
      Icc a b ⊆ closure {x : ℝ | ∃ m : ℕ, ∃ F : Finset (Finset (Fin m)),
        (∀ e ∈ F, e.card = r) ∧ F.Nonempty ∧
        Tendsto (fun n : ℕ => (extremalEdgeCount r F n : ℝ) / (n.choose r : ℝ))
          atTop (𝓝 x)} := by
  intro r hr
  obtain ⟨a, b, hab, hsub⟩ := paper_main r hr
  change Icc a b ⊆ closure (singleTuranSpectrum r) at hsub
  refine ⟨a, b, hab, hsub.trans (closure_mono ?_)⟩
  rintro x ⟨m, F, hF, rfl⟩
  refine ⟨m, F.edges, F.uniform, hF, ?_⟩
  have normalized :
      (fun n : ℕ => (extremalEdgeCount r F.edges n : ℝ) / (n.choose r : ℝ)) =
        F.extremalDensity := by
    funext n
    simp only [extremalEdgeCount_eq F, RGraph.extremalDensity]
  rw [normalized]
  exact RGraph.tendsto_turanDensity hF

end SingleSpectrum
