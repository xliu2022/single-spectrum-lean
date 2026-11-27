/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Turan.LagrangianLowerBound

/-! # Positive-order homomorphism-free approximations -/

@[expose] public section

namespace SingleSpectrum.RGraph

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Under the stated density--Lagrangian identity, finite homomorphism-free
targets of positive order approximate the ordinary Turán density from below.
The positive-order condition permits their use as substitution parts. -/
theorem exists_positive_noHom_lagrangian_near (F : RGraph r V)
    (hF : F.edges.Nonempty) (hbridge : F.turanDensity = homAvoidingLagrangianSup F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ T : RGraph r (Fin n), 0 < n ∧ ¬ Nonempty (Hom F T) ∧
      F.turanDensity - ε < T.lagrangian := by
  have hlt : F.turanDensity - ε < homAvoidingLagrangianSup F := by
    rw [← hbridge]
    linarith
  obtain ⟨a,⟨n,T,hT,rfl⟩,hnear⟩ :=
    exists_lt_of_lt_csSup (homAvoidingLagrangianValues_nonempty hF) hlt
  by_cases hn : n = 0
  · subst n
    refine ⟨1,empty,by decide,?_,?_⟩
    · rintro ⟨g⟩
      obtain ⟨e,he⟩ := hF
      have h := g.map_mem he
      simp at h
    · simpa only [lagrangian_empty,lagrangian_of_isEmpty] using hnear
  · exact ⟨n,T,by omega,hT,hnear⟩

end SingleSpectrum.RGraph
