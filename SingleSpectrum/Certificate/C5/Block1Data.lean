/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawTables

/-! # Concrete integer tables for C5 certificate block 1

This data module uses only the elementary lookup layer. Rows are separate
constants so no large table expression is elaborated together with Mathlib.
The exact identities involving these tables are checked in `Block1`.
-/

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace SingleSpectrum.C5Certificate.Block1

private def factorData_row0 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 17) (.node 2 (.leaf 60) (.leaf 5))) (.node 4 (.leaf 99) (.node 5 (.leaf (-37)) (.leaf 20)))) (.node 9 (.node 7 (.leaf 99) (.node 8 (.leaf (-37)) (.leaf 20))) (.node 10 (.leaf (-52)) (.node 11 (.leaf (-32)) (.leaf 25)))))

private def factorData_row1 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 4 (.leaf 162) (.node 5 (.leaf (-76)) (.leaf (-126))))) (.node 9 (.node 7 (.leaf (-162)) (.node 8 (.leaf 76) (.leaf 126))) (.node 10 (.leaf 0) (.node 11 (.leaf 0) (.leaf 0)))))

private def factorData_row2 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 80) (.node 2 (.leaf 29) (.leaf (-293)))) (.node 4 (.leaf (-61)) (.node 5 (.leaf (-81)) (.leaf 106)))) (.node 9 (.node 7 (.leaf (-61)) (.node 8 (.leaf (-81)) (.leaf 106))) (.node 10 (.leaf (-56)) (.node 11 (.leaf 37) (.leaf (-64))))))

private def factorData_row3 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-214)) (.node 2 (.leaf (-258)) (.leaf (-215)))) (.node 4 (.leaf 188) (.node 5 (.leaf (-6)) (.leaf (-6))))) (.node 9 (.node 7 (.leaf 188) (.node 8 (.leaf (-6)) (.leaf (-6)))) (.node 10 (.leaf 262) (.node 11 (.leaf 224) (.leaf 135)))))

private def factorData_row4 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 2 (.leaf 0) (.leaf 0))) (.node 4 (.leaf 323) (.node 5 (.leaf 268) (.leaf 256)))) (.node 9 (.node 7 (.leaf (-323)) (.node 8 (.leaf (-268)) (.leaf (-256)))) (.node 10 (.leaf 0) (.node 11 (.leaf 0) (.leaf 0)))))

private def factorData_row5 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-206)) (.node 2 (.leaf 225) (.leaf 95))) (.node 4 (.leaf (-334)) (.node 5 (.leaf (-153)) (.leaf 214)))) (.node 9 (.node 7 (.leaf (-334)) (.node 8 (.leaf (-153)) (.leaf 214))) (.node 10 (.leaf (-111)) (.node 11 (.leaf 69) (.leaf 1282)))))

def factorData : LookupTree (LookupTree Int) :=
  (.node 3 (.node 1 (.leaf factorData_row0) (.node 2 (.leaf factorData_row1) (.leaf factorData_row2))) (.node 4 (.leaf factorData_row3) (.node 5 (.leaf factorData_row4) (.leaf factorData_row5))))

private def gramData_row0 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 94921) (.node 2 (.leaf 12202) (.leaf 3085))) (.node 4 (.leaf 25375) (.node 5 (.leaf 25693) (.leaf (-33980))))) (.node 9 (.node 7 (.leaf 25375) (.node 8 (.leaf 25693) (.leaf (-33980)))) (.node 10 (.leaf (-38566)) (.node 11 (.leaf (-59734)) (.leaf (-297677))))))

private def gramData_row1 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 12202) (.node 2 (.leaf 121630) (.leaf 68648))) (.node 4 (.leaf (-119483)) (.node 5 (.leaf (-37446)) (.leaf 53972)))) (.node 9 (.node 7 (.leaf (-119483)) (.node 8 (.leaf (-37446)) (.leaf 53972))) (.node 10 (.leaf (-97315)) (.node 11 (.leaf (-43114)) (.leaf 253264)))))

private def gramData_row2 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 3085) (.node 2 (.leaf 68648) (.leaf 141124))) (.node 4 (.leaf (-53782)) (.node 5 (.leaf 10303) (.leaf (-9338))))) (.node 9 (.node 7 (.leaf (-53782)) (.node 8 (.leaf 10303) (.leaf (-9338)))) (.node 10 (.leaf (-50727)) (.node 11 (.leaf (-52606)) (.leaf 111642)))))

private def gramData_row3 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 25375) (.node 2 (.leaf (-119483)) (.leaf (-53782)))) (.node 4 (.leaf 290995) (.node 5 (.leaf 125504) (.leaf (-14814))))) (.node 9 (.node 7 (.leaf 29849) (.node 8 (.leaf (-23000)) (.leaf (-139366)))) (.node 10 (.leaf 84598) (.node 11 (.leaf 13641) (.leaf (-396429))))))

private def gramData_row4 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 25693) (.node 2 (.leaf (-37446)) (.leaf 10303))) (.node 4 (.leaf 125504) (.node 5 (.leaf 108975) (.leaf 36152)))) (.node 9 (.node 7 (.leaf (-23000)) (.node 8 (.leaf (-46225)) (.leaf (-120216)))) (.node 10 (.leaf 21871) (.node 11 (.leaf (-13714)) (.leaf (-192697))))))

private def gramData_row5 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-33980)) (.node 2 (.leaf 53972) (.leaf (-9338)))) (.node 4 (.leaf (-14814)) (.node 5 (.leaf 36152) (.leaf 138880)))) (.node 9 (.node 7 (.leaf (-139366)) (.node 8 (.leaf (-120216)) (.leaf (-23944)))) (.node 10 (.leaf (-32302)) (.node 11 (.leaf 16704) (.leaf 267254)))))

private def gramData_row6 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 25375) (.node 2 (.leaf (-119483)) (.leaf (-53782)))) (.node 4 (.leaf 29849) (.node 5 (.leaf (-23000)) (.leaf (-139366))))) (.node 9 (.node 7 (.leaf 290995) (.node 8 (.leaf 125504) (.leaf (-14814)))) (.node 10 (.leaf 84598) (.node 11 (.leaf 13641) (.leaf (-396429))))))

private def gramData_row7 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 25693) (.node 2 (.leaf (-37446)) (.leaf 10303))) (.node 4 (.leaf (-23000)) (.node 5 (.leaf (-46225)) (.leaf (-120216))))) (.node 9 (.node 7 (.leaf 125504) (.node 8 (.leaf 108975) (.leaf 36152))) (.node 10 (.leaf 21871) (.node 11 (.leaf (-13714)) (.leaf (-192697))))))

private def gramData_row8 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-33980)) (.node 2 (.leaf 53972) (.leaf (-9338)))) (.node 4 (.leaf (-139366)) (.node 5 (.leaf (-120216)) (.leaf (-23944))))) (.node 9 (.node 7 (.leaf (-14814)) (.node 8 (.leaf 36152) (.leaf 138880))) (.node 10 (.leaf (-32302)) (.node 11 (.leaf 16704) (.leaf 267254)))))

private def gramData_row9 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-38566)) (.node 2 (.leaf (-97315)) (.leaf (-50727)))) (.node 4 (.leaf 84598) (.node 5 (.leaf 21871) (.leaf (-32302))))) (.node 9 (.node 7 (.leaf 84598) (.node 8 (.leaf 21871) (.leaf (-32302)))) (.node 10 (.leaf 86805) (.node 11 (.leaf 50621) (.leaf (-104648))))))

private def gramData_row10 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-59734)) (.node 2 (.leaf (-43114)) (.leaf (-52606)))) (.node 4 (.leaf 13641) (.node 5 (.leaf (-13714)) (.leaf 16704)))) (.node 9 (.node 7 (.leaf 13641) (.node 8 (.leaf (-13714)) (.leaf 16704))) (.node 10 (.leaf 50621) (.node 11 (.leaf 57330) (.leaf 115530)))))

private def gramData_row11 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-297677)) (.node 2 (.leaf 253264) (.leaf 111642))) (.node 4 (.leaf (-396429)) (.node 5 (.leaf (-192697)) (.leaf 267254)))) (.node 9 (.node 7 (.leaf (-396429)) (.node 8 (.leaf (-192697)) (.leaf 267254))) (.node 10 (.leaf (-104648)) (.node 11 (.leaf 115530) (.leaf 1666470)))))

def gramData : LookupTree (LookupTree Int) :=
  (.node 6 (.node 3 (.node 1 (.leaf gramData_row0) (.node 2 (.leaf gramData_row1) (.leaf gramData_row2))) (.node 4 (.leaf gramData_row3) (.node 5 (.leaf gramData_row4) (.leaf gramData_row5)))) (.node 9 (.node 7 (.leaf gramData_row6) (.node 8 (.leaf gramData_row7) (.leaf gramData_row8))) (.node 10 (.leaf gramData_row9) (.node 11 (.leaf gramData_row10) (.leaf gramData_row11)))))

private def actionData_row0 : LookupTree Nat :=
  (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 2 (.leaf 1) (.leaf 2))) (.node 4 (.leaf 3) (.node 5 (.leaf 4) (.leaf 5)))) (.node 9 (.node 7 (.leaf 6) (.node 8 (.leaf 7) (.leaf 8))) (.node 10 (.leaf 9) (.node 11 (.leaf 10) (.leaf 11)))))

private def actionData_row1 : LookupTree Nat :=
  (.node 6 (.node 3 (.node 1 (.leaf 0) (.node 2 (.leaf 1) (.leaf 2))) (.node 4 (.leaf 6) (.node 5 (.leaf 7) (.leaf 8)))) (.node 9 (.node 7 (.leaf 3) (.node 8 (.leaf 4) (.leaf 5))) (.node 10 (.leaf 9) (.node 11 (.leaf 10) (.leaf 11)))))

def actionData : LookupTree (LookupTree Nat) :=
  (.node 1 (.leaf actionData_row0) (.leaf actionData_row1))

private def matrixData_row0 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 2278104) (.node 2 (.leaf 292848) (.leaf 74040))) (.node 4 (.leaf 609000) (.node 5 (.leaf 616632) (.leaf (-815520))))) (.node 9 (.node 7 (.leaf 609000) (.node 8 (.leaf 616632) (.leaf (-815520)))) (.node 10 (.leaf (-925584)) (.node 11 (.leaf (-1433616)) (.leaf (-7144248))))))

private def matrixData_row1 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 292848) (.node 2 (.leaf 2919120) (.leaf 1647552))) (.node 4 (.leaf (-2867592)) (.node 5 (.leaf (-898704)) (.leaf 1295328)))) (.node 9 (.node 7 (.leaf (-2867592)) (.node 8 (.leaf (-898704)) (.leaf 1295328))) (.node 10 (.leaf (-2335560)) (.node 11 (.leaf (-1034736)) (.leaf 6078336)))))

private def matrixData_row2 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 74040) (.node 2 (.leaf 1647552) (.leaf 3386976))) (.node 4 (.leaf (-1290768)) (.node 5 (.leaf 247272) (.leaf (-224112))))) (.node 9 (.node 7 (.leaf (-1290768)) (.node 8 (.leaf 247272) (.leaf (-224112)))) (.node 10 (.leaf (-1217448)) (.node 11 (.leaf (-1262544)) (.leaf 2679408)))))

private def matrixData_row3 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 609000) (.node 2 (.leaf (-2867592)) (.leaf (-1290768)))) (.node 4 (.leaf 6983880) (.node 5 (.leaf 3012096) (.leaf (-355536))))) (.node 9 (.node 7 (.leaf 716376) (.node 8 (.leaf (-552000)) (.leaf (-3344784)))) (.node 10 (.leaf 2030352) (.node 11 (.leaf 327384) (.leaf (-9514296))))))

private def matrixData_row4 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 616632) (.node 2 (.leaf (-898704)) (.leaf 247272))) (.node 4 (.leaf 3012096) (.node 5 (.leaf 2615400) (.leaf 867648)))) (.node 9 (.node 7 (.leaf (-552000)) (.node 8 (.leaf (-1109400)) (.leaf (-2885184)))) (.node 10 (.leaf 524904) (.node 11 (.leaf (-329136)) (.leaf (-4624728))))))

private def matrixData_row5 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-815520)) (.node 2 (.leaf 1295328) (.leaf (-224112)))) (.node 4 (.leaf (-355536)) (.node 5 (.leaf 867648) (.leaf 3333120)))) (.node 9 (.node 7 (.leaf (-3344784)) (.node 8 (.leaf (-2885184)) (.leaf (-574656)))) (.node 10 (.leaf (-775248)) (.node 11 (.leaf 400896) (.leaf 6414096)))))

private def matrixData_row6 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 609000) (.node 2 (.leaf (-2867592)) (.leaf (-1290768)))) (.node 4 (.leaf 716376) (.node 5 (.leaf (-552000)) (.leaf (-3344784))))) (.node 9 (.node 7 (.leaf 6983880) (.node 8 (.leaf 3012096) (.leaf (-355536)))) (.node 10 (.leaf 2030352) (.node 11 (.leaf 327384) (.leaf (-9514296))))))

private def matrixData_row7 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf 616632) (.node 2 (.leaf (-898704)) (.leaf 247272))) (.node 4 (.leaf (-552000)) (.node 5 (.leaf (-1109400)) (.leaf (-2885184))))) (.node 9 (.node 7 (.leaf 3012096) (.node 8 (.leaf 2615400) (.leaf 867648))) (.node 10 (.leaf 524904) (.node 11 (.leaf (-329136)) (.leaf (-4624728))))))

private def matrixData_row8 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-815520)) (.node 2 (.leaf 1295328) (.leaf (-224112)))) (.node 4 (.leaf (-3344784)) (.node 5 (.leaf (-2885184)) (.leaf (-574656))))) (.node 9 (.node 7 (.leaf (-355536)) (.node 8 (.leaf 867648) (.leaf 3333120))) (.node 10 (.leaf (-775248)) (.node 11 (.leaf 400896) (.leaf 6414096)))))

private def matrixData_row9 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-925584)) (.node 2 (.leaf (-2335560)) (.leaf (-1217448)))) (.node 4 (.leaf 2030352) (.node 5 (.leaf 524904) (.leaf (-775248))))) (.node 9 (.node 7 (.leaf 2030352) (.node 8 (.leaf 524904) (.leaf (-775248)))) (.node 10 (.leaf 2083320) (.node 11 (.leaf 1214904) (.leaf (-2511552))))))

private def matrixData_row10 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-1433616)) (.node 2 (.leaf (-1034736)) (.leaf (-1262544)))) (.node 4 (.leaf 327384) (.node 5 (.leaf (-329136)) (.leaf 400896)))) (.node 9 (.node 7 (.leaf 327384) (.node 8 (.leaf (-329136)) (.leaf 400896))) (.node 10 (.leaf 1214904) (.node 11 (.leaf 1375920) (.leaf 2772720)))))

private def matrixData_row11 : LookupTree Int :=
  (.node 6 (.node 3 (.node 1 (.leaf (-7144248)) (.node 2 (.leaf 6078336) (.leaf 2679408))) (.node 4 (.leaf (-9514296)) (.node 5 (.leaf (-4624728)) (.leaf 6414096)))) (.node 9 (.node 7 (.leaf (-9514296)) (.node 8 (.leaf (-4624728)) (.leaf 6414096))) (.node 10 (.leaf (-2511552)) (.node 11 (.leaf 2772720) (.leaf 39995280)))))

def matrixData : LookupTree (LookupTree Int) :=
  (.node 6 (.node 3 (.node 1 (.leaf matrixData_row0) (.node 2 (.leaf matrixData_row1) (.leaf matrixData_row2))) (.node 4 (.leaf matrixData_row3) (.node 5 (.leaf matrixData_row4) (.leaf matrixData_row5)))) (.node 9 (.node 7 (.leaf matrixData_row6) (.node 8 (.leaf matrixData_row7) (.leaf matrixData_row8))) (.node 10 (.leaf matrixData_row9) (.node 11 (.leaf matrixData_row10) (.leaf matrixData_row11)))))

def factor (t : Fin 6) (i : Fin 12) : Int := treeIntEntry factorData t i

def gram (i j : Fin 12) : Int := treeIntEntry gramData i j

def action (a : Fin 2) (i : Fin 12) : Fin 12 :=
  treeFinEntry actionData (by decide +kernel) a i

def matrix (i j : Fin 12) : Int := treeIntEntry matrixData i j

end SingleSpectrum.C5Certificate.Block1
