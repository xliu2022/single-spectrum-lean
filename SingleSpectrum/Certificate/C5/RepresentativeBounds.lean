/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.BoundLast
public import SingleSpectrum.Certificate.C5.BoundCheck0
public import SingleSpectrum.Certificate.C5.BoundCheck1
public import SingleSpectrum.Certificate.C5.BoundCheck2
public import SingleSpectrum.Certificate.C5.BoundCheck3
public import SingleSpectrum.Certificate.C5.BoundCheck4
public import SingleSpectrum.Certificate.C5.BoundCheck5
public import SingleSpectrum.Certificate.C5.BoundCheck6
public import SingleSpectrum.Certificate.C5.BoundCheck7
public import SingleSpectrum.Certificate.C5.BoundCheck8
public import SingleSpectrum.Certificate.C5.BoundCheck9
public import SingleSpectrum.Certificate.C5.BoundCheck10
public import SingleSpectrum.Certificate.C5.BoundCheck11
public import SingleSpectrum.Certificate.C5.BoundCheck12
public import SingleSpectrum.Certificate.C5.BoundCheck13
public import SingleSpectrum.Certificate.C5.BoundCheck14
public import SingleSpectrum.Certificate.C5.BoundCheck15
public import SingleSpectrum.Certificate.C5.BoundCheck16
public import SingleSpectrum.Certificate.C5.BoundCheck17
public import SingleSpectrum.Certificate.C5.BoundCheck18
public import SingleSpectrum.Certificate.C5.BoundCheck19
public import SingleSpectrum.Certificate.C5.BoundCheck20
public import SingleSpectrum.Certificate.C5.BoundCheck21
public import SingleSpectrum.Certificate.C5.BoundCheck22
public import SingleSpectrum.Certificate.C5.BoundCheck23
public import SingleSpectrum.Certificate.C5.BoundCheck24
public import SingleSpectrum.Certificate.C5.BoundCheck25
public import SingleSpectrum.Certificate.C5.BoundCheck26
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace SingleSpectrum.C5Certificate

theorem representative_bounds (i : Fin 835) : CertifiedBound (representative i) := by
  by_cases hlast : i.val = 834
  · have heq : i = 834 := Fin.ext hlast
    simpa only [heq] using representative_last_bound
  have hi : i.val < 834 := by omega
  by_cases h0 : i.val < 32
  · have h := representative_bounds_0 ⟨i.val - 0, by omega⟩
    have heq : (⟨0 + (i.val - 0), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 0 + (i.val - 0) = i.val
      omega
    simpa only [heq] using h
  by_cases h1 : i.val < 64
  · have h := representative_bounds_1 ⟨i.val - 32, by omega⟩
    have heq : (⟨32 + (i.val - 32), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 32 + (i.val - 32) = i.val
      omega
    simpa only [heq] using h
  by_cases h2 : i.val < 96
  · have h := representative_bounds_2 ⟨i.val - 64, by omega⟩
    have heq : (⟨64 + (i.val - 64), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 64 + (i.val - 64) = i.val
      omega
    simpa only [heq] using h
  by_cases h3 : i.val < 128
  · have h := representative_bounds_3 ⟨i.val - 96, by omega⟩
    have heq : (⟨96 + (i.val - 96), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 96 + (i.val - 96) = i.val
      omega
    simpa only [heq] using h
  by_cases h4 : i.val < 160
  · have h := representative_bounds_4 ⟨i.val - 128, by omega⟩
    have heq : (⟨128 + (i.val - 128), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 128 + (i.val - 128) = i.val
      omega
    simpa only [heq] using h
  by_cases h5 : i.val < 192
  · have h := representative_bounds_5 ⟨i.val - 160, by omega⟩
    have heq : (⟨160 + (i.val - 160), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 160 + (i.val - 160) = i.val
      omega
    simpa only [heq] using h
  by_cases h6 : i.val < 224
  · have h := representative_bounds_6 ⟨i.val - 192, by omega⟩
    have heq : (⟨192 + (i.val - 192), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 192 + (i.val - 192) = i.val
      omega
    simpa only [heq] using h
  by_cases h7 : i.val < 256
  · have h := representative_bounds_7 ⟨i.val - 224, by omega⟩
    have heq : (⟨224 + (i.val - 224), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 224 + (i.val - 224) = i.val
      omega
    simpa only [heq] using h
  by_cases h8 : i.val < 288
  · have h := representative_bounds_8 ⟨i.val - 256, by omega⟩
    have heq : (⟨256 + (i.val - 256), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 256 + (i.val - 256) = i.val
      omega
    simpa only [heq] using h
  by_cases h9 : i.val < 320
  · have h := representative_bounds_9 ⟨i.val - 288, by omega⟩
    have heq : (⟨288 + (i.val - 288), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 288 + (i.val - 288) = i.val
      omega
    simpa only [heq] using h
  by_cases h10 : i.val < 352
  · have h := representative_bounds_10 ⟨i.val - 320, by omega⟩
    have heq : (⟨320 + (i.val - 320), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 320 + (i.val - 320) = i.val
      omega
    simpa only [heq] using h
  by_cases h11 : i.val < 384
  · have h := representative_bounds_11 ⟨i.val - 352, by omega⟩
    have heq : (⟨352 + (i.val - 352), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 352 + (i.val - 352) = i.val
      omega
    simpa only [heq] using h
  by_cases h12 : i.val < 416
  · have h := representative_bounds_12 ⟨i.val - 384, by omega⟩
    have heq : (⟨384 + (i.val - 384), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 384 + (i.val - 384) = i.val
      omega
    simpa only [heq] using h
  by_cases h13 : i.val < 448
  · have h := representative_bounds_13 ⟨i.val - 416, by omega⟩
    have heq : (⟨416 + (i.val - 416), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 416 + (i.val - 416) = i.val
      omega
    simpa only [heq] using h
  by_cases h14 : i.val < 480
  · have h := representative_bounds_14 ⟨i.val - 448, by omega⟩
    have heq : (⟨448 + (i.val - 448), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 448 + (i.val - 448) = i.val
      omega
    simpa only [heq] using h
  by_cases h15 : i.val < 512
  · have h := representative_bounds_15 ⟨i.val - 480, by omega⟩
    have heq : (⟨480 + (i.val - 480), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 480 + (i.val - 480) = i.val
      omega
    simpa only [heq] using h
  by_cases h16 : i.val < 544
  · have h := representative_bounds_16 ⟨i.val - 512, by omega⟩
    have heq : (⟨512 + (i.val - 512), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 512 + (i.val - 512) = i.val
      omega
    simpa only [heq] using h
  by_cases h17 : i.val < 576
  · have h := representative_bounds_17 ⟨i.val - 544, by omega⟩
    have heq : (⟨544 + (i.val - 544), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 544 + (i.val - 544) = i.val
      omega
    simpa only [heq] using h
  by_cases h18 : i.val < 608
  · have h := representative_bounds_18 ⟨i.val - 576, by omega⟩
    have heq : (⟨576 + (i.val - 576), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 576 + (i.val - 576) = i.val
      omega
    simpa only [heq] using h
  by_cases h19 : i.val < 640
  · have h := representative_bounds_19 ⟨i.val - 608, by omega⟩
    have heq : (⟨608 + (i.val - 608), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 608 + (i.val - 608) = i.val
      omega
    simpa only [heq] using h
  by_cases h20 : i.val < 672
  · have h := representative_bounds_20 ⟨i.val - 640, by omega⟩
    have heq : (⟨640 + (i.val - 640), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 640 + (i.val - 640) = i.val
      omega
    simpa only [heq] using h
  by_cases h21 : i.val < 704
  · have h := representative_bounds_21 ⟨i.val - 672, by omega⟩
    have heq : (⟨672 + (i.val - 672), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 672 + (i.val - 672) = i.val
      omega
    simpa only [heq] using h
  by_cases h22 : i.val < 736
  · have h := representative_bounds_22 ⟨i.val - 704, by omega⟩
    have heq : (⟨704 + (i.val - 704), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 704 + (i.val - 704) = i.val
      omega
    simpa only [heq] using h
  by_cases h23 : i.val < 768
  · have h := representative_bounds_23 ⟨i.val - 736, by omega⟩
    have heq : (⟨736 + (i.val - 736), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 736 + (i.val - 736) = i.val
      omega
    simpa only [heq] using h
  by_cases h24 : i.val < 800
  · have h := representative_bounds_24 ⟨i.val - 768, by omega⟩
    have heq : (⟨768 + (i.val - 768), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 768 + (i.val - 768) = i.val
      omega
    simpa only [heq] using h
  by_cases h25 : i.val < 832
  · have h := representative_bounds_25 ⟨i.val - 800, by omega⟩
    have heq : (⟨800 + (i.val - 800), by omega⟩ : Fin 835) = i := by
      apply Fin.ext
      change 800 + (i.val - 800) = i.val
      omega
    simpa only [heq] using h
  have h := representative_bounds_26 ⟨i.val - 832, by omega⟩
  have heq : (⟨832 + (i.val - 832), by omega⟩ : Fin 835) = i := by
    apply Fin.ext
    change 832 + (i.val - 832) = i.val
    omega
  simpa only [heq] using h

end SingleSpectrum.C5Certificate
