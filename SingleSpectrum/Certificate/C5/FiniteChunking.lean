/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.FinCases

/-! # Combining bounded-memory finite certificate checks

Each chunk is a separate kernel-checked proposition. This elementary
indexing lemma combines the chunks without increasing the trusted base.
-/

@[expose] public section

namespace SingleSpectrum.C5Certificate

def blockFin {p q : ℕ} (a : Fin p) (b : Fin q) : Fin (p * q) :=
  ⟨a.val * q + b.val,
    lt_of_lt_of_le (Nat.add_lt_add_left b.isLt (a.val * q))
      (by simpa only [Nat.succ_mul] using
        Nat.mul_le_mul_right q (Nat.succ_le_of_lt a.isLt))⟩

theorem forall_fin_of_blocks {p q : ℕ} (hq : 0 < q) (P : Fin (p * q) → Prop)
    (h : ∀ a : Fin p, ∀ b : Fin q, P (blockFin a b)) : ∀ i, P i := by
  intro i
  let a : Fin p := ⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).mpr i.isLt⟩
  let b : Fin q := ⟨i.val % q, Nat.mod_lt _ hq⟩
  have hi : blockFin a b = i := by
    apply Fin.ext
    exact Nat.div_add_mod' i.val q
  simpa only [hi] using h a b

end SingleSpectrum.C5Certificate
