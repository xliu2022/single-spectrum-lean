/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.ExtensionCheck0
public import SingleSpectrum.Certificate.C5.ExtensionCheck1
public import SingleSpectrum.Certificate.C5.ExtensionCheck2
public import SingleSpectrum.Certificate.C5.ExtensionCheck3
public import SingleSpectrum.Certificate.C5.ExtensionCheck4
public import SingleSpectrum.Certificate.C5.ExtensionCheck5
public import SingleSpectrum.Certificate.C5.ExtensionCheck6
public import SingleSpectrum.Certificate.C5.ExtensionCheck7
public import SingleSpectrum.Certificate.C5.ExtensionCheck8
public import SingleSpectrum.Certificate.C5.ExtensionCheck9
public import SingleSpectrum.Certificate.C5.ExtensionCheck10
public import SingleSpectrum.Certificate.C5.ExtensionCheck11
public import SingleSpectrum.Certificate.C5.ExtensionCheck12
public import SingleSpectrum.Certificate.C5.ExtensionCheck13
public import SingleSpectrum.Certificate.C5.ExtensionCheck14
public import SingleSpectrum.Certificate.C5.ExtensionCheck15
public import SingleSpectrum.Certificate.C5.ExtensionCheck16
public import SingleSpectrum.Certificate.C5.ExtensionCheck17
public import SingleSpectrum.Certificate.C5.ExtensionCheck18
public import SingleSpectrum.Certificate.C5.ExtensionCheck19
public import SingleSpectrum.Certificate.C5.ExtensionCheck20
public import SingleSpectrum.Certificate.C5.ExtensionCheck21
public import SingleSpectrum.Certificate.C5.ExtensionCheck22
public import SingleSpectrum.Certificate.C5.ExtensionCheck23
public import SingleSpectrum.Certificate.C5.ExtensionCheck24
public import SingleSpectrum.Certificate.C5.ExtensionCheck25
public import SingleSpectrum.Certificate.C5.ExtensionCheck26
public import SingleSpectrum.Certificate.C5.ExtensionCheck27
public import SingleSpectrum.Certificate.C5.ExtensionCheck28
public import SingleSpectrum.Certificate.C5.ExtensionCheck29
public import SingleSpectrum.Certificate.C5.ExtensionCheck30
public import SingleSpectrum.Certificate.C5.ExtensionCheck31
public import SingleSpectrum.Certificate.C5.ExtensionCheck32
public import SingleSpectrum.Certificate.C5.ExtensionCheck33
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SingleSpectrum.C5Certificate

theorem extensionReductions_valid : ExtensionReductionsValid := by
  intro i
  fin_cases i
  · exact extensionReduction_0
  · exact extensionReduction_1
  · exact extensionReduction_2
  · exact extensionReduction_3
  · exact extensionReduction_4
  · exact extensionReduction_5
  · exact extensionReduction_6
  · exact extensionReduction_7
  · exact extensionReduction_8
  · exact extensionReduction_9
  · exact extensionReduction_10
  · exact extensionReduction_11
  · exact extensionReduction_12
  · exact extensionReduction_13
  · exact extensionReduction_14
  · exact extensionReduction_15
  · exact extensionReduction_16
  · exact extensionReduction_17
  · exact extensionReduction_18
  · exact extensionReduction_19
  · exact extensionReduction_20
  · exact extensionReduction_21
  · exact extensionReduction_22
  · exact extensionReduction_23
  · exact extensionReduction_24
  · exact extensionReduction_25
  · exact extensionReduction_26
  · exact extensionReduction_27
  · exact extensionReduction_28
  · exact extensionReduction_29
  · exact extensionReduction_30
  · exact extensionReduction_31
  · exact extensionReduction_32
  · exact extensionReduction_33

end SingleSpectrum.C5Certificate
