/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
import SingleSpectrum.Certificate.C5.ExtensionCheck0
import SingleSpectrum.Certificate.C5.ExtensionCheck1
import SingleSpectrum.Certificate.C5.ExtensionCheck2
import SingleSpectrum.Certificate.C5.ExtensionCheck3
import SingleSpectrum.Certificate.C5.ExtensionCheck4
import SingleSpectrum.Certificate.C5.ExtensionCheck5
import SingleSpectrum.Certificate.C5.ExtensionCheck6
import SingleSpectrum.Certificate.C5.ExtensionCheck7
import SingleSpectrum.Certificate.C5.ExtensionCheck8
import SingleSpectrum.Certificate.C5.ExtensionCheck9
import SingleSpectrum.Certificate.C5.ExtensionCheck10
import SingleSpectrum.Certificate.C5.ExtensionCheck11
import SingleSpectrum.Certificate.C5.ExtensionCheck12
import SingleSpectrum.Certificate.C5.ExtensionCheck13
import SingleSpectrum.Certificate.C5.ExtensionCheck14
import SingleSpectrum.Certificate.C5.ExtensionCheck15
import SingleSpectrum.Certificate.C5.ExtensionCheck16
import SingleSpectrum.Certificate.C5.ExtensionCheck17
import SingleSpectrum.Certificate.C5.ExtensionCheck18
import SingleSpectrum.Certificate.C5.ExtensionCheck19
import SingleSpectrum.Certificate.C5.ExtensionCheck20
import SingleSpectrum.Certificate.C5.ExtensionCheck21
import SingleSpectrum.Certificate.C5.ExtensionCheck22
import SingleSpectrum.Certificate.C5.ExtensionCheck23
import SingleSpectrum.Certificate.C5.ExtensionCheck24
import SingleSpectrum.Certificate.C5.ExtensionCheck25
import SingleSpectrum.Certificate.C5.ExtensionCheck26
import SingleSpectrum.Certificate.C5.ExtensionCheck27
import SingleSpectrum.Certificate.C5.ExtensionCheck28
import SingleSpectrum.Certificate.C5.ExtensionCheck29
import SingleSpectrum.Certificate.C5.ExtensionCheck30
import SingleSpectrum.Certificate.C5.ExtensionCheck31
import SingleSpectrum.Certificate.C5.ExtensionCheck32
import SingleSpectrum.Certificate.C5.ExtensionCheck33
import Mathlib.Tactic.FinCases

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
