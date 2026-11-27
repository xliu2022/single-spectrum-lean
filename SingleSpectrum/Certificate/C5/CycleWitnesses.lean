/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
import SingleSpectrum.Certificate.C5.Representatives
import SingleSpectrum.Certificate.C5.Encoding

/-! # Actual hypergraph maps supplied by the finite forbidden-cycle records -/

namespace SingleSpectrum.C5Certificate
open RGraph

theorem cycleMap_preserves : ∀ i : Fin 72, ∀ e ∈ tightFiveCycle.edges,
    e.image (cycleMap i) ∈ (decodeSix (cycleMask i)).edges := by decide +kernel

def cycleHom (i : Fin 72) : Hom tightFiveCycle (decodeSix (cycleMask i)) where
  toFun := cycleMap i
  map_edge := cycleMap_preserves i


end SingleSpectrum.C5Certificate
