/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Hypergraph.Basic
public import Mathlib.Algebra.Group.Fin.Basic

/-! # The finite configurations used by Chen--Liu

All finite checks use kernel-checked `decide`, never `native_decide`.
-/

@[expose] public section

namespace SingleSpectrum

def tightFiveCycle : RGraph 3 (Fin 5) where
  edges := {{0,1,2}, {1,2,3}, {2,3,4}, {3,4,0}, {4,0,1}}
  uniform := by decide

def rootedJ : RGraph 3 (Fin 4) where
  edges := {{0,1,2}, {0,1,3}, {0,2,3}}
  uniform := by decide

/-- The paper's `B={123,124,125,345}`, with labels shifted to `0,...,4`. -/
def fourEdgeB : RGraph 3 (Fin 5) where
  edges := {{0,1,2}, {0,1,3}, {0,1,4}, {2,3,4}}
  uniform := by decide

theorem tightFiveCycle_twoCovered : tightFiveCycle.TwoCovered := by
  unfold RGraph.TwoCovered
  decide
theorem rootedJ_twoCovered : rootedJ.TwoCovered := by
  unfold RGraph.TwoCovered
  decide
theorem fourEdgeB_twoCovered : fourEdgeB.TwoCovered := by
  unfold RGraph.TwoCovered
  decide

def TightCycleTriple (a b c : Fin 5) : Prop := {a,b,c} ∈ tightFiveCycle.edges

instance (a b c : Fin 5) : Decidable (TightCycleTriple a b c) := inferInstanceAs
  (Decidable ({a,b,c} ∈ tightFiveCycle.edges))

def cycleRotation (k : Fin 5) : Equiv.Perm (Fin 5) where
  toFun x := k+x
  invFun x := x-k
  left_inv x := by simp
  right_inv x := by simp

def cycleReflection (k : Fin 5) : Equiv.Perm (Fin 5) where
  toFun x := k-x
  invFun x := k-x
  left_inv x := by simp
  right_inv x := by simp

theorem cycleRotation_preserves : ∀ k a b c : Fin 5,
    TightCycleTriple a b c →
      TightCycleTriple (cycleRotation k a) (cycleRotation k b) (cycleRotation k c) := by
  decide

theorem cycleReflection_preserves : ∀ k a b c : Fin 5,
    TightCycleTriple a b c →
      TightCycleTriple (cycleReflection k a) (cycleReflection k b) (cycleReflection k c) := by
  decide

private theorem cycle_choose_direction : ∀ p q : Fin 5, p ≠ q →
    TightCycleTriple p q (q+1) ∨ TightCycleTriple p q (q-1) := by decide

/-- After completing an arbitrary pair to an edge, the latter two vertices can
be made the images of `0,1` under a cycle automorphism. -/
theorem tightCycle_pair_normalization {p q : Fin 5} (hpq : p ≠ q) :
    ∃ e : Equiv.Perm (Fin 5), e 0 = q ∧ TightCycleTriple p q (e 1) ∧
      ∀ a b c, TightCycleTriple a b c → TightCycleTriple (e a) (e b) (e c) := by
  rcases cycle_choose_direction p q hpq with h | h
  · exact ⟨cycleRotation q, by simp [cycleRotation], h, cycleRotation_preserves q⟩
  · exact ⟨cycleReflection q, by simp [cycleReflection], h, cycleReflection_preserves q⟩

theorem tightCycle_zero_one : ∀ a : Fin 5, a = 2 ∨ a = 4 →
    TightCycleTriple 0 1 a := by decide

theorem tightCycle_zero_four : ∀ a : Fin 5, a = 1 ∨ a = 3 →
    TightCycleTriple 0 4 a := by decide

/-- The finite covering step in the monochromatic propagation proof. -/
theorem tightCycle_cover_by_two_palettes : ∀ c : Fin 5,
    ∃ a b : Fin 5, (a = 2 ∨ a = 4) ∧ (b = 1 ∨ b = 3) ∧ TightCycleTriple a b c := by
  decide

/-- The local two-edge configuration used to compare adjacent columns in
Lemma 5.2: the second edge replaces the first vertex and keeps the other pair. -/
theorem tightCycle_repeated_pair : ∀ u v : Fin 5, u ≠ v →
    ∃ w u' : Fin 5, u' ≠ u ∧ TightCycleTriple u v w ∧ TightCycleTriple u' v w := by
  decide

end SingleSpectrum
