/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Analysis.FiniteGram
public import SingleSpectrum.Certificate.C5.Block0
public import SingleSpectrum.Certificate.C5.Block1
public import SingleSpectrum.Certificate.C5.Block2
public import SingleSpectrum.Certificate.C5.Block3
public import SingleSpectrum.Certificate.C5.Block4
public import SingleSpectrum.Certificate.C5.Block5
public import SingleSpectrum.Certificate.C5.Block6

/-! # Positive semidefiniteness of every integer flag matrix -/

@[expose] public section

namespace SingleSpectrum.C5Certificate
open scoped BigOperators

theorem block0_nonnegative :
    QuadraticNonnegative (fun i j => (Block0.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block0.kernel Block0.fullFactor
    (fun _ : Fin 1 => 24) Block0.kernel_gram

theorem block1_nonnegative :
    QuadraticNonnegative (fun i j => (Block1.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block1.kernel Block1.fullFactor
    (fun _ : Fin 2 => 12) Block1.kernel_gram

theorem block2_nonnegative :
    QuadraticNonnegative (fun i j => (Block2.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block2.kernel Block2.fullFactor
    (fun _ : Fin 24 => 1) Block2.kernel_gram

theorem block3_nonnegative :
    QuadraticNonnegative (fun i j => (Block3.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block3.kernel Block3.fullFactor
    (fun _ : Fin 6 => 4) Block3.kernel_gram

theorem block4_nonnegative :
    QuadraticNonnegative (fun i j => (Block4.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block4.kernel Block4.fullFactor
    (fun _ : Fin 4 => 6) Block4.kernel_gram

theorem block5_nonnegative :
    QuadraticNonnegative (fun i j => (Block5.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block5.kernel Block5.fullFactor
    (fun _ : Fin 6 => 4) Block5.kernel_gram

theorem block6_nonnegative :
    QuadraticNonnegative (fun i j => (Block6.kernel i j : ℝ)) :=
  quadraticNonnegative_integer_gram Block6.kernel Block6.fullFactor
    (fun _ : Fin 24 => 1) Block6.kernel_gram

end SingleSpectrum.C5Certificate
