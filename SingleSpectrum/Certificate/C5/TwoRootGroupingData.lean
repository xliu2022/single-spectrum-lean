/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawTables

/-! # Pure tables for the 45 two-root orbits

The original row order is the existing `permutationPackedRows` order.  A code
is `16 * orbit + symmetry`.  All uses of these tables are certified separately
by inverse, role-index and Boolean-kernel equalities.
-/

@[expose] public section

set_option maxRecDepth 32768

namespace SingleSpectrum.C5Certificate

private def twoRootCodeData_row0 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 4)) (.node 3 (.leaf 16) (.leaf 20))) (.node 6 (.node 5 (.leaf 36) (.leaf 32)) (.node 7 (.leaf 2) (.leaf 6)))) (.node 12 (.node 10 (.node 9 (.leaf 40) (.leaf 44)) (.node 11 (.leaf 28) (.leaf 24))) (.node 14 (.node 13 (.leaf 42) (.leaf 46)) (.node 15 (.leaf 18) (.leaf 22)))))

private def twoRootCodeData_row1 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 8) (.leaf 12)) (.node 3 (.leaf 30) (.leaf 26))) (.node 6 (.node 5 (.leaf 14) (.leaf 10)) (.node 7 (.leaf 38) (.leaf 34)))) (.node 12 (.node 10 (.node 9 (.leaf 48) (.leaf 52)) (.node 11 (.leaf 64) (.leaf 68))) (.node 14 (.node 13 (.leaf 84) (.leaf 80)) (.node 15 (.leaf 50) (.leaf 54)))))

private def twoRootCodeData_row2 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 88) (.leaf 92)) (.node 3 (.leaf 76) (.leaf 72))) (.node 6 (.node 5 (.leaf 90) (.leaf 94)) (.node 7 (.leaf 66) (.leaf 70)))) (.node 12 (.node 10 (.node 9 (.leaf 56) (.leaf 60)) (.node 11 (.leaf 78) (.leaf 74))) (.node 14 (.node 13 (.leaf 62) (.leaf 58)) (.node 15 (.leaf 86) (.leaf 82)))))

private def twoRootCodeData_row3 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 98) (.leaf 102)) (.node 3 (.leaf 136) (.leaf 140))) (.node 6 (.node 5 (.leaf 124) (.leaf 120)) (.node 7 (.leaf 96) (.leaf 100)))) (.node 12 (.node 10 (.node 9 (.leaf 112) (.leaf 116)) (.node 11 (.leaf 132) (.leaf 128))) (.node 14 (.node 13 (.leaf 114) (.leaf 118)) (.node 15 (.leaf 138) (.leaf 142)))))

private def twoRootCodeData_row4 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 108) (.leaf 104)) (.node 3 (.leaf 134) (.leaf 130))) (.node 6 (.node 5 (.leaf 106) (.leaf 110)) (.node 7 (.leaf 126) (.leaf 122)))) (.node 12 (.node 10 (.node 9 (.leaf 184) (.leaf 188)) (.node 11 (.leaf 146) (.leaf 150))) (.node 14 (.node 13 (.leaf 168) (.leaf 172)) (.node 15 (.leaf 186) (.leaf 190)))))

private def twoRootCodeData_row5 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 162) (.leaf 166)) (.node 3 (.leaf 152) (.leaf 156))) (.node 6 (.node 5 (.leaf 160) (.leaf 164)) (.node 7 (.leaf 144) (.leaf 148)))) (.node 12 (.node 10 (.node 9 (.leaf 176) (.leaf 180)) (.node 11 (.leaf 154) (.leaf 158))) (.node 14 (.node 13 (.leaf 182) (.leaf 178)) (.node 15 (.leaf 170) (.leaf 174)))))

private def twoRootCodeData_row6 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 236) (.leaf 232)) (.node 3 (.leaf 220) (.leaf 216))) (.node 6 (.node 5 (.leaf 198) (.leaf 194)) (.node 7 (.leaf 238) (.leaf 234)))) (.node 12 (.node 10 (.node 9 (.leaf 204) (.leaf 200)) (.node 11 (.leaf 214) (.leaf 210))) (.node 14 (.node 13 (.leaf 206) (.leaf 202)) (.node 15 (.leaf 222) (.leaf 218)))))

private def twoRootCodeData_row7 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 226) (.leaf 230)) (.node 3 (.leaf 212) (.leaf 208))) (.node 6 (.node 5 (.leaf 228) (.leaf 224)) (.node 7 (.leaf 196) (.leaf 192)))) (.node 12 (.node 10 (.node 9 (.leaf 1) (.leaf 5)) (.node 11 (.leaf 17) (.leaf 21))) (.node 14 (.node 13 (.leaf 37) (.leaf 33)) (.node 15 (.leaf 3) (.leaf 7)))))

private def twoRootCodeData_row8 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 41) (.leaf 45)) (.node 3 (.leaf 29) (.leaf 25))) (.node 6 (.node 5 (.leaf 43) (.leaf 47)) (.node 7 (.leaf 19) (.leaf 23)))) (.node 12 (.node 10 (.node 9 (.leaf 9) (.leaf 13)) (.node 11 (.leaf 31) (.leaf 27))) (.node 14 (.node 13 (.leaf 15) (.leaf 11)) (.node 15 (.leaf 39) (.leaf 35)))))

private def twoRootCodeData_row9 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 240) (.leaf 244)) (.node 3 (.leaf 256) (.leaf 260))) (.node 6 (.node 5 (.leaf 276) (.leaf 272)) (.node 7 (.leaf 242) (.leaf 246)))) (.node 12 (.node 10 (.node 9 (.leaf 280) (.leaf 284)) (.node 11 (.leaf 268) (.leaf 264))) (.node 14 (.node 13 (.leaf 282) (.leaf 286)) (.node 15 (.leaf 258) (.leaf 262)))))

private def twoRootCodeData_row10 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 248) (.leaf 252)) (.node 3 (.leaf 270) (.leaf 266))) (.node 6 (.node 5 (.leaf 254) (.leaf 250)) (.node 7 (.leaf 278) (.leaf 274)))) (.node 12 (.node 10 (.node 9 (.leaf 290) (.leaf 294)) (.node 11 (.leaf 328) (.leaf 332))) (.node 14 (.node 13 (.leaf 316) (.leaf 312)) (.node 15 (.leaf 288) (.leaf 292)))))

private def twoRootCodeData_row11 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 304) (.leaf 308)) (.node 3 (.leaf 324) (.leaf 320))) (.node 6 (.node 5 (.leaf 306) (.leaf 310)) (.node 7 (.leaf 330) (.leaf 334)))) (.node 12 (.node 10 (.node 9 (.leaf 300) (.leaf 296)) (.node 11 (.leaf 326) (.leaf 322))) (.node 14 (.node 13 (.leaf 298) (.leaf 302)) (.node 15 (.leaf 318) (.leaf 314)))))

private def twoRootCodeData_row12 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 376) (.leaf 380)) (.node 3 (.leaf 338) (.leaf 342))) (.node 6 (.node 5 (.leaf 360) (.leaf 364)) (.node 7 (.leaf 378) (.leaf 382)))) (.node 12 (.node 10 (.node 9 (.leaf 354) (.leaf 358)) (.node 11 (.leaf 344) (.leaf 348))) (.node 14 (.node 13 (.leaf 352) (.leaf 356)) (.node 15 (.leaf 336) (.leaf 340)))))

private def twoRootCodeData_row13 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 368) (.leaf 372)) (.node 3 (.leaf 346) (.leaf 350))) (.node 6 (.node 5 (.leaf 374) (.leaf 370)) (.node 7 (.leaf 362) (.leaf 366)))) (.node 12 (.node 10 (.node 9 (.leaf 428) (.leaf 424)) (.node 11 (.leaf 412) (.leaf 408))) (.node 14 (.node 13 (.leaf 390) (.leaf 386)) (.node 15 (.leaf 430) (.leaf 426)))))

private def twoRootCodeData_row14 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 396) (.leaf 392)) (.node 3 (.leaf 406) (.leaf 402))) (.node 6 (.node 5 (.leaf 398) (.leaf 394)) (.node 7 (.leaf 414) (.leaf 410)))) (.node 12 (.node 10 (.node 9 (.leaf 418) (.leaf 422)) (.node 11 (.leaf 404) (.leaf 400))) (.node 14 (.node 13 (.leaf 420) (.leaf 416)) (.node 15 (.leaf 388) (.leaf 384)))))

private def twoRootCodeData_row15 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 241) (.leaf 245)) (.node 3 (.leaf 257) (.leaf 261))) (.node 6 (.node 5 (.leaf 277) (.leaf 273)) (.node 7 (.leaf 243) (.leaf 247)))) (.node 12 (.node 10 (.node 9 (.leaf 281) (.leaf 285)) (.node 11 (.leaf 269) (.leaf 265))) (.node 14 (.node 13 (.leaf 283) (.leaf 287)) (.node 15 (.leaf 259) (.leaf 263)))))

private def twoRootCodeData_row16 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 249) (.leaf 253)) (.node 3 (.leaf 271) (.leaf 267))) (.node 6 (.node 5 (.leaf 255) (.leaf 251)) (.node 7 (.leaf 279) (.leaf 275)))) (.node 12 (.node 10 (.node 9 (.leaf 49) (.leaf 53)) (.node 11 (.leaf 65) (.leaf 69))) (.node 14 (.node 13 (.leaf 85) (.leaf 81)) (.node 15 (.leaf 51) (.leaf 55)))))

private def twoRootCodeData_row17 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 89) (.leaf 93)) (.node 3 (.leaf 77) (.leaf 73))) (.node 6 (.node 5 (.leaf 91) (.leaf 95)) (.node 7 (.leaf 67) (.leaf 71)))) (.node 12 (.node 10 (.node 9 (.leaf 57) (.leaf 61)) (.node 11 (.leaf 79) (.leaf 75))) (.node 14 (.node 13 (.leaf 63) (.leaf 59)) (.node 15 (.leaf 87) (.leaf 83)))))

private def twoRootCodeData_row18 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 432) (.leaf 436)) (.node 3 (.leaf 448) (.leaf 452))) (.node 6 (.node 5 (.leaf 468) (.leaf 464)) (.node 7 (.leaf 434) (.leaf 438)))) (.node 12 (.node 10 (.node 9 (.leaf 472) (.leaf 476)) (.node 11 (.leaf 460) (.leaf 456))) (.node 14 (.node 13 (.leaf 474) (.leaf 478)) (.node 15 (.leaf 450) (.leaf 454)))))

private def twoRootCodeData_row19 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 440) (.leaf 444)) (.node 3 (.leaf 462) (.leaf 458))) (.node 6 (.node 5 (.leaf 446) (.leaf 442)) (.node 7 (.leaf 470) (.leaf 466)))) (.node 12 (.node 10 (.node 9 (.leaf 496) (.leaf 500)) (.node 11 (.leaf 480) (.leaf 484))) (.node 14 (.node 13 (.leaf 512) (.leaf 516)) (.node 15 (.leaf 498) (.leaf 502)))))

private def twoRootCodeData_row20 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 522) (.leaf 526)) (.node 3 (.leaf 492) (.leaf 488))) (.node 6 (.node 5 (.leaf 520) (.leaf 524)) (.node 7 (.leaf 482) (.leaf 486)))) (.node 12 (.node 10 (.node 9 (.leaf 504) (.leaf 508)) (.node 11 (.leaf 494) (.leaf 490))) (.node 14 (.node 13 (.leaf 510) (.leaf 506)) (.node 15 (.leaf 514) (.leaf 518)))))

private def twoRootCodeData_row21 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 548) (.leaf 544)) (.node 3 (.leaf 564) (.leaf 560))) (.node 6 (.node 5 (.leaf 532) (.leaf 528)) (.node 7 (.leaf 550) (.leaf 546)))) (.node 12 (.node 10 (.node 9 (.leaf 536) (.leaf 540)) (.node 11 (.leaf 574) (.leaf 570))) (.node 14 (.node 13 (.leaf 538) (.leaf 542)) (.node 15 (.leaf 566) (.leaf 562)))))

private def twoRootCodeData_row22 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 554) (.leaf 558)) (.node 3 (.leaf 572) (.leaf 568))) (.node 6 (.node 5 (.leaf 556) (.leaf 552)) (.node 7 (.leaf 534) (.leaf 530)))) (.node 12 (.node 10 (.node 9 (.leaf 291) (.leaf 295)) (.node 11 (.leaf 329) (.leaf 333))) (.node 14 (.node 13 (.leaf 317) (.leaf 313)) (.node 15 (.leaf 289) (.leaf 293)))))

private def twoRootCodeData_row23 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 305) (.leaf 309)) (.node 3 (.leaf 325) (.leaf 321))) (.node 6 (.node 5 (.leaf 307) (.leaf 311)) (.node 7 (.leaf 331) (.leaf 335)))) (.node 12 (.node 10 (.node 9 (.leaf 301) (.leaf 297)) (.node 11 (.leaf 327) (.leaf 323))) (.node 14 (.node 13 (.leaf 299) (.leaf 303)) (.node 15 (.leaf 319) (.leaf 315)))))

private def twoRootCodeData_row24 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 435) (.leaf 439)) (.node 3 (.leaf 473) (.leaf 477))) (.node 6 (.node 5 (.leaf 461) (.leaf 457)) (.node 7 (.leaf 433) (.leaf 437)))) (.node 12 (.node 10 (.node 9 (.leaf 449) (.leaf 453)) (.node 11 (.leaf 469) (.leaf 465))) (.node 14 (.node 13 (.leaf 451) (.leaf 455)) (.node 15 (.leaf 475) (.leaf 479)))))

private def twoRootCodeData_row25 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 445) (.leaf 441)) (.node 3 (.leaf 471) (.leaf 467))) (.node 6 (.node 5 (.leaf 443) (.leaf 447)) (.node 7 (.leaf 463) (.leaf 459)))) (.node 12 (.node 10 (.node 9 (.leaf 99) (.leaf 103)) (.node 11 (.leaf 137) (.leaf 141))) (.node 14 (.node 13 (.leaf 125) (.leaf 121)) (.node 15 (.leaf 97) (.leaf 101)))))

private def twoRootCodeData_row26 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 113) (.leaf 117)) (.node 3 (.leaf 133) (.leaf 129))) (.node 6 (.node 5 (.leaf 115) (.leaf 119)) (.node 7 (.leaf 139) (.leaf 143)))) (.node 12 (.node 10 (.node 9 (.leaf 109) (.leaf 105)) (.node 11 (.leaf 135) (.leaf 131))) (.node 14 (.node 13 (.leaf 107) (.leaf 111)) (.node 15 (.leaf 127) (.leaf 123)))))

private def twoRootCodeData_row27 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 594) (.leaf 598)) (.node 3 (.leaf 618) (.leaf 622))) (.node 6 (.node 5 (.leaf 588) (.leaf 584)) (.node 7 (.leaf 592) (.leaf 596)))) (.node 12 (.node 10 (.node 9 (.leaf 576) (.leaf 580)) (.node 11 (.leaf 608) (.leaf 612))) (.node 14 (.node 13 (.leaf 578) (.leaf 582)) (.node 15 (.leaf 616) (.leaf 620)))))

private def twoRootCodeData_row28 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 604) (.leaf 600)) (.node 3 (.leaf 610) (.leaf 614))) (.node 6 (.node 5 (.leaf 602) (.leaf 606)) (.node 7 (.leaf 590) (.leaf 586)))) (.node 12 (.node 10 (.node 9 (.leaf 646) (.leaf 642)) (.node 11 (.leaf 632) (.leaf 636))) (.node 14 (.node 13 (.leaf 670) (.leaf 666)) (.node 15 (.leaf 644) (.leaf 640)))))

private def twoRootCodeData_row29 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 660) (.leaf 656)) (.node 3 (.leaf 628) (.leaf 624))) (.node 6 (.node 5 (.leaf 662) (.leaf 658)) (.node 7 (.leaf 634) (.leaf 638)))) (.node 12 (.node 10 (.node 9 (.leaf 654) (.leaf 650)) (.node 11 (.leaf 630) (.leaf 626))) (.node 14 (.node 13 (.leaf 648) (.leaf 652)) (.node 15 (.leaf 668) (.leaf 664)))))

private def twoRootCodeData_row30 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 377) (.leaf 381)) (.node 3 (.leaf 339) (.leaf 343))) (.node 6 (.node 5 (.leaf 361) (.leaf 365)) (.node 7 (.leaf 379) (.leaf 383)))) (.node 12 (.node 10 (.node 9 (.leaf 355) (.leaf 359)) (.node 11 (.leaf 345) (.leaf 349))) (.node 14 (.node 13 (.leaf 353) (.leaf 357)) (.node 15 (.leaf 337) (.leaf 341)))))

private def twoRootCodeData_row31 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 369) (.leaf 373)) (.node 3 (.leaf 347) (.leaf 351))) (.node 6 (.node 5 (.leaf 375) (.leaf 371)) (.node 7 (.leaf 363) (.leaf 367)))) (.node 12 (.node 10 (.node 9 (.leaf 521) (.leaf 525)) (.node 11 (.leaf 483) (.leaf 487))) (.node 14 (.node 13 (.leaf 505) (.leaf 509)) (.node 15 (.leaf 523) (.leaf 527)))))

private def twoRootCodeData_row32 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 499) (.leaf 503)) (.node 3 (.leaf 489) (.leaf 493))) (.node 6 (.node 5 (.leaf 497) (.leaf 501)) (.node 7 (.leaf 481) (.leaf 485)))) (.node 12 (.node 10 (.node 9 (.leaf 513) (.leaf 517)) (.node 11 (.leaf 491) (.leaf 495))) (.node 14 (.node 13 (.leaf 519) (.leaf 515)) (.node 15 (.leaf 507) (.leaf 511)))))

private def twoRootCodeData_row33 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 619) (.leaf 623)) (.node 3 (.leaf 595) (.leaf 599))) (.node 6 (.node 5 (.leaf 585) (.leaf 589)) (.node 7 (.leaf 617) (.leaf 621)))) (.node 12 (.node 10 (.node 9 (.leaf 579) (.leaf 583)) (.node 11 (.leaf 601) (.leaf 605))) (.node 14 (.node 13 (.leaf 577) (.leaf 581)) (.node 15 (.leaf 593) (.leaf 597)))))

private def twoRootCodeData_row34 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 613) (.leaf 609)) (.node 3 (.leaf 603) (.leaf 607))) (.node 6 (.node 5 (.leaf 611) (.leaf 615)) (.node 7 (.leaf 587) (.leaf 591)))) (.node 12 (.node 10 (.node 9 (.leaf 185) (.leaf 189)) (.node 11 (.leaf 147) (.leaf 151))) (.node 14 (.node 13 (.leaf 169) (.leaf 173)) (.node 15 (.leaf 187) (.leaf 191)))))

private def twoRootCodeData_row35 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 163) (.leaf 167)) (.node 3 (.leaf 153) (.leaf 157))) (.node 6 (.node 5 (.leaf 161) (.leaf 165)) (.node 7 (.leaf 145) (.leaf 149)))) (.node 12 (.node 10 (.node 9 (.leaf 177) (.leaf 181)) (.node 11 (.leaf 155) (.leaf 159))) (.node 14 (.node 13 (.leaf 183) (.leaf 179)) (.node 15 (.leaf 171) (.leaf 175)))))

private def twoRootCodeData_row36 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 680) (.leaf 684)) (.node 3 (.leaf 694) (.leaf 690))) (.node 6 (.node 5 (.leaf 714) (.leaf 718)) (.node 7 (.leaf 682) (.leaf 686)))) (.node 12 (.node 10 (.node 9 (.leaf 710) (.leaf 706)) (.node 11 (.leaf 698) (.leaf 702))) (.node 14 (.node 13 (.leaf 708) (.leaf 704)) (.node 15 (.leaf 692) (.leaf 688)))))

private def twoRootCodeData_row37 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 672) (.leaf 676)) (.node 3 (.leaf 696) (.leaf 700))) (.node 6 (.node 5 (.leaf 678) (.leaf 674)) (.node 7 (.leaf 712) (.leaf 716)))) (.node 12 (.node 10 (.node 9 (.leaf 429) (.leaf 425)) (.node 11 (.leaf 413) (.leaf 409))) (.node 14 (.node 13 (.leaf 391) (.leaf 387)) (.node 15 (.leaf 431) (.leaf 427)))))

private def twoRootCodeData_row38 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 397) (.leaf 393)) (.node 3 (.leaf 407) (.leaf 403))) (.node 6 (.node 5 (.leaf 399) (.leaf 395)) (.node 7 (.leaf 415) (.leaf 411)))) (.node 12 (.node 10 (.node 9 (.leaf 419) (.leaf 423)) (.node 11 (.leaf 405) (.leaf 401))) (.node 14 (.node 13 (.leaf 421) (.leaf 417)) (.node 15 (.leaf 389) (.leaf 385)))))

private def twoRootCodeData_row39 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 573) (.leaf 569)) (.node 3 (.leaf 557) (.leaf 553))) (.node 6 (.node 5 (.leaf 535) (.leaf 531)) (.node 7 (.leaf 575) (.leaf 571)))) (.node 12 (.node 10 (.node 9 (.leaf 541) (.leaf 537)) (.node 11 (.leaf 551) (.leaf 547))) (.node 14 (.node 13 (.leaf 543) (.leaf 539)) (.node 15 (.leaf 559) (.leaf 555)))))

private def twoRootCodeData_row40 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 563) (.leaf 567)) (.node 3 (.leaf 549) (.leaf 545))) (.node 6 (.node 5 (.leaf 565) (.leaf 561)) (.node 7 (.leaf 533) (.leaf 529)))) (.node 12 (.node 10 (.node 9 (.leaf 671) (.leaf 667)) (.node 11 (.leaf 637) (.leaf 633))) (.node 14 (.node 13 (.leaf 647) (.leaf 643)) (.node 15 (.leaf 669) (.leaf 665)))))

private def twoRootCodeData_row41 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 653) (.leaf 649)) (.node 3 (.leaf 631) (.leaf 627))) (.node 6 (.node 5 (.leaf 655) (.leaf 651)) (.node 7 (.leaf 639) (.leaf 635)))) (.node 12 (.node 10 (.node 9 (.leaf 663) (.leaf 659)) (.node 11 (.leaf 629) (.leaf 625))) (.node 14 (.node 13 (.leaf 657) (.leaf 661)) (.node 15 (.leaf 645) (.leaf 641)))))

private def twoRootCodeData_row42 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 685) (.leaf 681)) (.node 3 (.leaf 719) (.leaf 715))) (.node 6 (.node 5 (.leaf 691) (.leaf 695)) (.node 7 (.leaf 687) (.leaf 683)))) (.node 12 (.node 10 (.node 9 (.leaf 703) (.leaf 699)) (.node 11 (.leaf 707) (.leaf 711))) (.node 14 (.node 13 (.leaf 701) (.leaf 697)) (.node 15 (.leaf 717) (.leaf 713)))))

private def twoRootCodeData_row43 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 675) (.leaf 679)) (.node 3 (.leaf 705) (.leaf 709))) (.node 6 (.node 5 (.leaf 677) (.leaf 673)) (.node 7 (.leaf 689) (.leaf 693)))) (.node 12 (.node 10 (.node 9 (.leaf 237) (.leaf 233)) (.node 11 (.leaf 221) (.leaf 217))) (.node 14 (.node 13 (.leaf 199) (.leaf 195)) (.node 15 (.leaf 239) (.leaf 235)))))

private def twoRootCodeData_row44 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 205) (.leaf 201)) (.node 3 (.leaf 215) (.leaf 211))) (.node 6 (.node 5 (.leaf 207) (.leaf 203)) (.node 7 (.leaf 223) (.leaf 219)))) (.node 12 (.node 10 (.node 9 (.leaf 227) (.leaf 231)) (.node 11 (.leaf 213) (.leaf 209))) (.node 14 (.node 13 (.leaf 229) (.leaf 225)) (.node 15 (.leaf 197) (.leaf 193)))))

def twoRootCodeData : LookupTree (LookupTree Nat) :=
  (.node 22 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf twoRootCodeData_row0) (.leaf twoRootCodeData_row1)) (.node 3 (.leaf twoRootCodeData_row2) (.node 4 (.leaf twoRootCodeData_row3) (.leaf twoRootCodeData_row4)))) (.node 8 (.node 6 (.leaf twoRootCodeData_row5) (.node 7 (.leaf twoRootCodeData_row6) (.leaf twoRootCodeData_row7))) (.node 9 (.leaf twoRootCodeData_row8) (.node 10 (.leaf twoRootCodeData_row9) (.leaf twoRootCodeData_row10))))) (.node 16 (.node 13 (.node 12 (.leaf twoRootCodeData_row11) (.leaf twoRootCodeData_row12)) (.node 14 (.leaf twoRootCodeData_row13) (.node 15 (.leaf twoRootCodeData_row14) (.leaf twoRootCodeData_row15)))) (.node 19 (.node 17 (.leaf twoRootCodeData_row16) (.node 18 (.leaf twoRootCodeData_row17) (.leaf twoRootCodeData_row18))) (.node 20 (.leaf twoRootCodeData_row19) (.node 21 (.leaf twoRootCodeData_row20) (.leaf twoRootCodeData_row21)))))) (.node 33 (.node 27 (.node 24 (.node 23 (.leaf twoRootCodeData_row22) (.leaf twoRootCodeData_row23)) (.node 25 (.leaf twoRootCodeData_row24) (.node 26 (.leaf twoRootCodeData_row25) (.leaf twoRootCodeData_row26)))) (.node 30 (.node 28 (.leaf twoRootCodeData_row27) (.node 29 (.leaf twoRootCodeData_row28) (.leaf twoRootCodeData_row29))) (.node 31 (.leaf twoRootCodeData_row30) (.node 32 (.leaf twoRootCodeData_row31) (.leaf twoRootCodeData_row32))))) (.node 39 (.node 36 (.node 34 (.leaf twoRootCodeData_row33) (.node 35 (.leaf twoRootCodeData_row34) (.leaf twoRootCodeData_row35))) (.node 37 (.leaf twoRootCodeData_row36) (.node 38 (.leaf twoRootCodeData_row37) (.leaf twoRootCodeData_row38)))) (.node 42 (.node 40 (.leaf twoRootCodeData_row39) (.node 41 (.leaf twoRootCodeData_row40) (.leaf twoRootCodeData_row41))) (.node 43 (.leaf twoRootCodeData_row42) (.node 44 (.leaf twoRootCodeData_row43) (.leaf twoRootCodeData_row44)))))))

private def twoRootInverseData_row0 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 120)) (.node 3 (.leaf 6) (.leaf 126))) (.node 6 (.node 5 (.leaf 1) (.leaf 121)) (.node 7 (.leaf 7) (.leaf 127)))) (.node 12 (.node 10 (.node 9 (.leaf 16) (.leaf 136)) (.node 11 (.leaf 21) (.leaf 141))) (.node 14 (.node 13 (.leaf 17) (.leaf 137)) (.node 15 (.leaf 20) (.leaf 140)))))

private def twoRootInverseData_row1 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 122)) (.node 3 (.leaf 14) (.leaf 134))) (.node 6 (.node 5 (.leaf 3) (.leaf 123)) (.node 7 (.leaf 15) (.leaf 135)))) (.node 12 (.node 10 (.node 9 (.leaf 11) (.leaf 131)) (.node 11 (.leaf 19) (.leaf 139))) (.node 14 (.node 13 (.leaf 10) (.leaf 130)) (.node 15 (.leaf 18) (.leaf 138)))))

private def twoRootInverseData_row2 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 125)) (.node 3 (.leaf 23) (.leaf 143))) (.node 6 (.node 5 (.leaf 4) (.leaf 124)) (.node 7 (.leaf 22) (.leaf 142)))) (.node 12 (.node 10 (.node 9 (.leaf 8) (.leaf 128)) (.node 11 (.leaf 12) (.leaf 132))) (.node 14 (.node 13 (.leaf 9) (.leaf 129)) (.node 15 (.leaf 13) (.leaf 133)))))

private def twoRootInverseData_row3 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 24) (.leaf 264)) (.node 3 (.leaf 30) (.leaf 270))) (.node 6 (.node 5 (.leaf 25) (.leaf 265)) (.node 7 (.leaf 31) (.leaf 271)))) (.node 12 (.node 10 (.node 9 (.leaf 40) (.leaf 280)) (.node 11 (.leaf 45) (.leaf 285))) (.node 14 (.node 13 (.leaf 41) (.leaf 281)) (.node 15 (.leaf 44) (.leaf 284)))))

private def twoRootInverseData_row4 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 26) (.leaf 266)) (.node 3 (.leaf 38) (.leaf 278))) (.node 6 (.node 5 (.leaf 27) (.leaf 267)) (.node 7 (.leaf 39) (.leaf 279)))) (.node 12 (.node 10 (.node 9 (.leaf 35) (.leaf 275)) (.node 11 (.leaf 43) (.leaf 283))) (.node 14 (.node 13 (.leaf 34) (.leaf 274)) (.node 15 (.leaf 42) (.leaf 282)))))

private def twoRootInverseData_row5 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 29) (.leaf 269)) (.node 3 (.leaf 47) (.leaf 287))) (.node 6 (.node 5 (.leaf 28) (.leaf 268)) (.node 7 (.leaf 46) (.leaf 286)))) (.node 12 (.node 10 (.node 9 (.leaf 32) (.leaf 272)) (.node 11 (.leaf 36) (.leaf 276))) (.node 14 (.node 13 (.leaf 33) (.leaf 273)) (.node 15 (.leaf 37) (.leaf 277)))))

private def twoRootInverseData_row6 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 54) (.leaf 414)) (.node 3 (.leaf 48) (.leaf 408))) (.node 6 (.node 5 (.leaf 55) (.leaf 415)) (.node 7 (.leaf 49) (.leaf 409)))) (.node 12 (.node 10 (.node 9 (.leaf 65) (.leaf 425)) (.node 11 (.leaf 68) (.leaf 428))) (.node 14 (.node 13 (.leaf 64) (.leaf 424)) (.node 15 (.leaf 69) (.leaf 429)))))

private def twoRootInverseData_row7 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 56) (.leaf 416)) (.node 3 (.leaf 60) (.leaf 420))) (.node 6 (.node 5 (.leaf 57) (.leaf 417)) (.node 7 (.leaf 61) (.leaf 421)))) (.node 12 (.node 10 (.node 9 (.leaf 53) (.leaf 413)) (.node 11 (.leaf 71) (.leaf 431))) (.node 14 (.node 13 (.leaf 52) (.leaf 412)) (.node 15 (.leaf 70) (.leaf 430)))))

private def twoRootInverseData_row8 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 59) (.leaf 419)) (.node 3 (.leaf 67) (.leaf 427))) (.node 6 (.node 5 (.leaf 58) (.leaf 418)) (.node 7 (.leaf 66) (.leaf 426)))) (.node 12 (.node 10 (.node 9 (.leaf 50) (.leaf 410)) (.node 11 (.leaf 62) (.leaf 422))) (.node 14 (.node 13 (.leaf 51) (.leaf 411)) (.node 15 (.leaf 63) (.leaf 423)))))

private def twoRootInverseData_row9 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 86) (.leaf 566)) (.node 3 (.leaf 74) (.leaf 554))) (.node 6 (.node 5 (.leaf 87) (.leaf 567)) (.node 7 (.leaf 75) (.leaf 555)))) (.node 12 (.node 10 (.node 9 (.leaf 82) (.leaf 562)) (.node 11 (.leaf 90) (.leaf 570))) (.node 14 (.node 13 (.leaf 83) (.leaf 563)) (.node 15 (.leaf 91) (.leaf 571)))))

private def twoRootInverseData_row10 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 84) (.leaf 564)) (.node 3 (.leaf 80) (.leaf 560))) (.node 6 (.node 5 (.leaf 85) (.leaf 565)) (.node 7 (.leaf 81) (.leaf 561)))) (.node 12 (.node 10 (.node 9 (.leaf 76) (.leaf 556)) (.node 11 (.leaf 94) (.leaf 574))) (.node 14 (.node 13 (.leaf 77) (.leaf 557)) (.node 15 (.leaf 95) (.leaf 575)))))

private def twoRootInverseData_row11 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 88) (.leaf 568)) (.node 3 (.leaf 93) (.leaf 573))) (.node 6 (.node 5 (.leaf 89) (.leaf 569)) (.node 7 (.leaf 92) (.leaf 572)))) (.node 12 (.node 10 (.node 9 (.leaf 72) (.leaf 552)) (.node 11 (.leaf 78) (.leaf 558))) (.node 14 (.node 13 (.leaf 73) (.leaf 553)) (.node 15 (.leaf 79) (.leaf 559)))))

private def twoRootInverseData_row12 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 119) (.leaf 719)) (.node 3 (.leaf 101) (.leaf 701))) (.node 6 (.node 5 (.leaf 118) (.leaf 718)) (.node 7 (.leaf 100) (.leaf 700)))) (.node 12 (.node 10 (.node 9 (.leaf 105) (.leaf 705)) (.node 11 (.leaf 109) (.leaf 709))) (.node 14 (.node 13 (.leaf 104) (.leaf 704)) (.node 15 (.leaf 108) (.leaf 708)))))

private def twoRootInverseData_row13 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 115) (.leaf 715)) (.node 3 (.leaf 107) (.leaf 707))) (.node 6 (.node 5 (.leaf 114) (.leaf 714)) (.node 7 (.leaf 106) (.leaf 706)))) (.node 12 (.node 10 (.node 9 (.leaf 99) (.leaf 699)) (.node 11 (.leaf 111) (.leaf 711))) (.node 14 (.node 13 (.leaf 98) (.leaf 698)) (.node 15 (.leaf 110) (.leaf 710)))))

private def twoRootInverseData_row14 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 117) (.leaf 717)) (.node 3 (.leaf 112) (.leaf 712))) (.node 6 (.node 5 (.leaf 116) (.leaf 716)) (.node 7 (.leaf 113) (.leaf 713)))) (.node 12 (.node 10 (.node 9 (.leaf 97) (.leaf 697)) (.node 11 (.leaf 103) (.leaf 703))) (.node 14 (.node 13 (.leaf 96) (.leaf 696)) (.node 15 (.leaf 102) (.leaf 702)))))

private def twoRootInverseData_row15 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 144) (.leaf 240)) (.node 3 (.leaf 150) (.leaf 246))) (.node 6 (.node 5 (.leaf 145) (.leaf 241)) (.node 7 (.leaf 151) (.leaf 247)))) (.node 12 (.node 10 (.node 9 (.leaf 160) (.leaf 256)) (.node 11 (.leaf 165) (.leaf 261))) (.node 14 (.node 13 (.leaf 161) (.leaf 257)) (.node 15 (.leaf 164) (.leaf 260)))))

private def twoRootInverseData_row16 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 146) (.leaf 242)) (.node 3 (.leaf 158) (.leaf 254))) (.node 6 (.node 5 (.leaf 147) (.leaf 243)) (.node 7 (.leaf 159) (.leaf 255)))) (.node 12 (.node 10 (.node 9 (.leaf 155) (.leaf 251)) (.node 11 (.leaf 163) (.leaf 259))) (.node 14 (.node 13 (.leaf 154) (.leaf 250)) (.node 15 (.leaf 162) (.leaf 258)))))

private def twoRootInverseData_row17 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 149) (.leaf 245)) (.node 3 (.leaf 167) (.leaf 263))) (.node 6 (.node 5 (.leaf 148) (.leaf 244)) (.node 7 (.leaf 166) (.leaf 262)))) (.node 12 (.node 10 (.node 9 (.leaf 152) (.leaf 248)) (.node 11 (.leaf 156) (.leaf 252))) (.node 14 (.node 13 (.leaf 153) (.leaf 249)) (.node 15 (.leaf 157) (.leaf 253)))))

private def twoRootInverseData_row18 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 174) (.leaf 366)) (.node 3 (.leaf 168) (.leaf 360))) (.node 6 (.node 5 (.leaf 175) (.leaf 367)) (.node 7 (.leaf 169) (.leaf 361)))) (.node 12 (.node 10 (.node 9 (.leaf 185) (.leaf 377)) (.node 11 (.leaf 188) (.leaf 380))) (.node 14 (.node 13 (.leaf 184) (.leaf 376)) (.node 15 (.leaf 189) (.leaf 381)))))

private def twoRootInverseData_row19 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 176) (.leaf 368)) (.node 3 (.leaf 180) (.leaf 372))) (.node 6 (.node 5 (.leaf 177) (.leaf 369)) (.node 7 (.leaf 181) (.leaf 373)))) (.node 12 (.node 10 (.node 9 (.leaf 173) (.leaf 365)) (.node 11 (.leaf 191) (.leaf 383))) (.node 14 (.node 13 (.leaf 172) (.leaf 364)) (.node 15 (.leaf 190) (.leaf 382)))))

private def twoRootInverseData_row20 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 179) (.leaf 371)) (.node 3 (.leaf 187) (.leaf 379))) (.node 6 (.node 5 (.leaf 178) (.leaf 370)) (.node 7 (.leaf 186) (.leaf 378)))) (.node 12 (.node 10 (.node 9 (.leaf 170) (.leaf 362)) (.node 11 (.leaf 182) (.leaf 374))) (.node 14 (.node 13 (.leaf 171) (.leaf 363)) (.node 15 (.leaf 183) (.leaf 375)))))

private def twoRootInverseData_row21 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 206) (.leaf 494)) (.node 3 (.leaf 194) (.leaf 482))) (.node 6 (.node 5 (.leaf 207) (.leaf 495)) (.node 7 (.leaf 195) (.leaf 483)))) (.node 12 (.node 10 (.node 9 (.leaf 202) (.leaf 490)) (.node 11 (.leaf 210) (.leaf 498))) (.node 14 (.node 13 (.leaf 203) (.leaf 491)) (.node 15 (.leaf 211) (.leaf 499)))))

private def twoRootInverseData_row22 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 204) (.leaf 492)) (.node 3 (.leaf 200) (.leaf 488))) (.node 6 (.node 5 (.leaf 205) (.leaf 493)) (.node 7 (.leaf 201) (.leaf 489)))) (.node 12 (.node 10 (.node 9 (.leaf 196) (.leaf 484)) (.node 11 (.leaf 214) (.leaf 502))) (.node 14 (.node 13 (.leaf 197) (.leaf 485)) (.node 15 (.leaf 215) (.leaf 503)))))

private def twoRootInverseData_row23 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 208) (.leaf 496)) (.node 3 (.leaf 213) (.leaf 501))) (.node 6 (.node 5 (.leaf 209) (.leaf 497)) (.node 7 (.leaf 212) (.leaf 500)))) (.node 12 (.node 10 (.node 9 (.leaf 192) (.leaf 480)) (.node 11 (.leaf 198) (.leaf 486))) (.node 14 (.node 13 (.leaf 193) (.leaf 481)) (.node 15 (.leaf 199) (.leaf 487)))))

private def twoRootInverseData_row24 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 239) (.leaf 623)) (.node 3 (.leaf 221) (.leaf 605))) (.node 6 (.node 5 (.leaf 238) (.leaf 622)) (.node 7 (.leaf 220) (.leaf 604)))) (.node 12 (.node 10 (.node 9 (.leaf 225) (.leaf 609)) (.node 11 (.leaf 229) (.leaf 613))) (.node 14 (.node 13 (.leaf 224) (.leaf 608)) (.node 15 (.leaf 228) (.leaf 612)))))

private def twoRootInverseData_row25 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 235) (.leaf 619)) (.node 3 (.leaf 227) (.leaf 611))) (.node 6 (.node 5 (.leaf 234) (.leaf 618)) (.node 7 (.leaf 226) (.leaf 610)))) (.node 12 (.node 10 (.node 9 (.leaf 219) (.leaf 603)) (.node 11 (.leaf 231) (.leaf 615))) (.node 14 (.node 13 (.leaf 218) (.leaf 602)) (.node 15 (.leaf 230) (.leaf 614)))))

private def twoRootInverseData_row26 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 237) (.leaf 621)) (.node 3 (.leaf 232) (.leaf 616))) (.node 6 (.node 5 (.leaf 236) (.leaf 620)) (.node 7 (.leaf 233) (.leaf 617)))) (.node 12 (.node 10 (.node 9 (.leaf 217) (.leaf 601)) (.node 11 (.leaf 223) (.leaf 607))) (.node 14 (.node 13 (.leaf 216) (.leaf 600)) (.node 15 (.leaf 222) (.leaf 606)))))

private def twoRootInverseData_row27 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 288) (.leaf 390)) (.node 3 (.leaf 294) (.leaf 384))) (.node 6 (.node 5 (.leaf 289) (.leaf 391)) (.node 7 (.leaf 295) (.leaf 385)))) (.node 12 (.node 10 (.node 9 (.leaf 304) (.leaf 401)) (.node 11 (.leaf 309) (.leaf 404))) (.node 14 (.node 13 (.leaf 305) (.leaf 400)) (.node 15 (.leaf 308) (.leaf 405)))))

private def twoRootInverseData_row28 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 290) (.leaf 392)) (.node 3 (.leaf 302) (.leaf 396))) (.node 6 (.node 5 (.leaf 291) (.leaf 393)) (.node 7 (.leaf 303) (.leaf 397)))) (.node 12 (.node 10 (.node 9 (.leaf 299) (.leaf 389)) (.node 11 (.leaf 307) (.leaf 407))) (.node 14 (.node 13 (.leaf 298) (.leaf 388)) (.node 15 (.leaf 306) (.leaf 406)))))

private def twoRootInverseData_row29 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 293) (.leaf 395)) (.node 3 (.leaf 311) (.leaf 403))) (.node 6 (.node 5 (.leaf 292) (.leaf 394)) (.node 7 (.leaf 310) (.leaf 402)))) (.node 12 (.node 10 (.node 9 (.leaf 296) (.leaf 386)) (.node 11 (.leaf 300) (.leaf 398))) (.node 14 (.node 13 (.leaf 297) (.leaf 387)) (.node 15 (.leaf 301) (.leaf 399)))))

private def twoRootInverseData_row30 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 314) (.leaf 518)) (.node 3 (.leaf 326) (.leaf 506))) (.node 6 (.node 5 (.leaf 315) (.leaf 519)) (.node 7 (.leaf 327) (.leaf 507)))) (.node 12 (.node 10 (.node 9 (.leaf 323) (.leaf 514)) (.node 11 (.leaf 331) (.leaf 522))) (.node 14 (.node 13 (.leaf 322) (.leaf 515)) (.node 15 (.leaf 330) (.leaf 523)))))

private def twoRootInverseData_row31 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 312) (.leaf 516)) (.node 3 (.leaf 318) (.leaf 512))) (.node 6 (.node 5 (.leaf 313) (.leaf 517)) (.node 7 (.leaf 319) (.leaf 513)))) (.node 12 (.node 10 (.node 9 (.leaf 328) (.leaf 508)) (.node 11 (.leaf 333) (.leaf 526))) (.node 14 (.node 13 (.leaf 329) (.leaf 509)) (.node 15 (.leaf 332) (.leaf 527)))))

private def twoRootInverseData_row32 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 316) (.leaf 520)) (.node 3 (.leaf 334) (.leaf 525))) (.node 6 (.node 5 (.leaf 317) (.leaf 521)) (.node 7 (.leaf 335) (.leaf 524)))) (.node 12 (.node 10 (.node 9 (.leaf 324) (.leaf 504)) (.node 11 (.leaf 320) (.leaf 510))) (.node 14 (.node 13 (.leaf 325) (.leaf 505)) (.node 15 (.leaf 321) (.leaf 511)))))

private def twoRootInverseData_row33 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 341) (.leaf 647)) (.node 3 (.leaf 359) (.leaf 629))) (.node 6 (.node 5 (.leaf 340) (.leaf 646)) (.node 7 (.leaf 358) (.leaf 628)))) (.node 12 (.node 10 (.node 9 (.leaf 344) (.leaf 633)) (.node 11 (.leaf 348) (.leaf 637))) (.node 14 (.node 13 (.leaf 345) (.leaf 632)) (.node 15 (.leaf 349) (.leaf 636)))))

private def twoRootInverseData_row34 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 337) (.leaf 643)) (.node 3 (.leaf 343) (.leaf 635))) (.node 6 (.node 5 (.leaf 336) (.leaf 642)) (.node 7 (.leaf 342) (.leaf 634)))) (.node 12 (.node 10 (.node 9 (.leaf 357) (.leaf 627)) (.node 11 (.leaf 352) (.leaf 639))) (.node 14 (.node 13 (.leaf 356) (.leaf 626)) (.node 15 (.leaf 353) (.leaf 638)))))

private def twoRootInverseData_row35 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 339) (.leaf 645)) (.node 3 (.leaf 351) (.leaf 640))) (.node 6 (.node 5 (.leaf 338) (.leaf 644)) (.node 7 (.leaf 350) (.leaf 641)))) (.node 12 (.node 10 (.node 9 (.leaf 355) (.leaf 625)) (.node 11 (.leaf 347) (.leaf 631))) (.node 14 (.node 13 (.leaf 354) (.leaf 624)) (.node 15 (.leaf 346) (.leaf 630)))))

private def twoRootInverseData_row36 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 440) (.leaf 540)) (.node 3 (.leaf 444) (.leaf 536))) (.node 6 (.node 5 (.leaf 441) (.leaf 541)) (.node 7 (.leaf 445) (.leaf 537)))) (.node 12 (.node 10 (.node 9 (.leaf 437) (.leaf 532)) (.node 11 (.leaf 455) (.leaf 550))) (.node 14 (.node 13 (.leaf 436) (.leaf 533)) (.node 15 (.leaf 454) (.leaf 551)))))

private def twoRootInverseData_row37 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 438) (.leaf 542)) (.node 3 (.leaf 432) (.leaf 530))) (.node 6 (.node 5 (.leaf 439) (.leaf 543)) (.node 7 (.leaf 433) (.leaf 531)))) (.node 12 (.node 10 (.node 9 (.leaf 449) (.leaf 538)) (.node 11 (.leaf 452) (.leaf 546))) (.node 14 (.node 13 (.leaf 448) (.leaf 539)) (.node 15 (.leaf 453) (.leaf 547)))))

private def twoRootInverseData_row38 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 442) (.leaf 545)) (.node 3 (.leaf 450) (.leaf 548))) (.node 6 (.node 5 (.leaf 443) (.leaf 544)) (.node 7 (.leaf 451) (.leaf 549)))) (.node 12 (.node 10 (.node 9 (.leaf 446) (.leaf 534)) (.node 11 (.leaf 434) (.leaf 528))) (.node 14 (.node 13 (.leaf 447) (.leaf 535)) (.node 15 (.leaf 435) (.leaf 529)))))

private def twoRootInverseData_row39 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 467) (.leaf 667)) (.node 3 (.leaf 475) (.leaf 659))) (.node 6 (.node 5 (.leaf 466) (.leaf 666)) (.node 7 (.leaf 474) (.leaf 658)))) (.node 12 (.node 10 (.node 9 (.leaf 458) (.leaf 651)) (.node 11 (.leaf 470) (.leaf 663))) (.node 14 (.node 13 (.leaf 459) (.leaf 650)) (.node 15 (.leaf 471) (.leaf 662)))))

private def twoRootInverseData_row40 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 463) (.leaf 671)) (.node 3 (.leaf 457) (.leaf 653))) (.node 6 (.node 5 (.leaf 462) (.leaf 670)) (.node 7 (.leaf 456) (.leaf 652)))) (.node 12 (.node 10 (.node 9 (.leaf 476) (.leaf 657)) (.node 11 (.leaf 473) (.leaf 661))) (.node 14 (.node 13 (.leaf 477) (.leaf 656)) (.node 15 (.leaf 472) (.leaf 660)))))

private def twoRootInverseData_row41 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 465) (.leaf 668)) (.node 3 (.leaf 469) (.leaf 665))) (.node 6 (.node 5 (.leaf 464) (.leaf 669)) (.node 7 (.leaf 468) (.leaf 664)))) (.node 12 (.node 10 (.node 9 (.leaf 479) (.leaf 655)) (.node 11 (.leaf 461) (.leaf 649))) (.node 14 (.node 13 (.leaf 478) (.leaf 654)) (.node 15 (.leaf 460) (.leaf 648)))))

private def twoRootInverseData_row42 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 592) (.leaf 693)) (.node 3 (.leaf 597) (.leaf 688))) (.node 6 (.node 5 (.leaf 593) (.leaf 692)) (.node 7 (.leaf 596) (.leaf 689)))) (.node 12 (.node 10 (.node 9 (.leaf 576) (.leaf 673)) (.node 11 (.leaf 582) (.leaf 679))) (.node 14 (.node 13 (.leaf 577) (.leaf 672)) (.node 15 (.leaf 583) (.leaf 678)))))

private def twoRootInverseData_row43 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 591) (.leaf 694)) (.node 3 (.leaf 579) (.leaf 676))) (.node 6 (.node 5 (.leaf 590) (.leaf 695)) (.node 7 (.leaf 578) (.leaf 677)))) (.node 12 (.node 10 (.node 9 (.leaf 594) (.leaf 685)) (.node 11 (.leaf 586) (.leaf 681))) (.node 14 (.node 13 (.leaf 595) (.leaf 684)) (.node 15 (.leaf 587) (.leaf 680)))))

private def twoRootInverseData_row44 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 589) (.leaf 690)) (.node 3 (.leaf 585) (.leaf 682))) (.node 6 (.node 5 (.leaf 588) (.leaf 691)) (.node 7 (.leaf 584) (.leaf 683)))) (.node 12 (.node 10 (.node 9 (.leaf 598) (.leaf 687)) (.node 11 (.leaf 580) (.leaf 675))) (.node 14 (.node 13 (.leaf 599) (.leaf 686)) (.node 15 (.leaf 581) (.leaf 674)))))

def twoRootInverseData : LookupTree (LookupTree Nat) :=
  (.node 22 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf twoRootInverseData_row0) (.leaf twoRootInverseData_row1)) (.node 3 (.leaf twoRootInverseData_row2) (.node 4 (.leaf twoRootInverseData_row3) (.leaf twoRootInverseData_row4)))) (.node 8 (.node 6 (.leaf twoRootInverseData_row5) (.node 7 (.leaf twoRootInverseData_row6) (.leaf twoRootInverseData_row7))) (.node 9 (.leaf twoRootInverseData_row8) (.node 10 (.leaf twoRootInverseData_row9) (.leaf twoRootInverseData_row10))))) (.node 16 (.node 13 (.node 12 (.leaf twoRootInverseData_row11) (.leaf twoRootInverseData_row12)) (.node 14 (.leaf twoRootInverseData_row13) (.node 15 (.leaf twoRootInverseData_row14) (.leaf twoRootInverseData_row15)))) (.node 19 (.node 17 (.leaf twoRootInverseData_row16) (.node 18 (.leaf twoRootInverseData_row17) (.leaf twoRootInverseData_row18))) (.node 20 (.leaf twoRootInverseData_row19) (.node 21 (.leaf twoRootInverseData_row20) (.leaf twoRootInverseData_row21)))))) (.node 33 (.node 27 (.node 24 (.node 23 (.leaf twoRootInverseData_row22) (.leaf twoRootInverseData_row23)) (.node 25 (.leaf twoRootInverseData_row24) (.node 26 (.leaf twoRootInverseData_row25) (.leaf twoRootInverseData_row26)))) (.node 30 (.node 28 (.leaf twoRootInverseData_row27) (.node 29 (.leaf twoRootInverseData_row28) (.leaf twoRootInverseData_row29))) (.node 31 (.leaf twoRootInverseData_row30) (.node 32 (.leaf twoRootInverseData_row31) (.leaf twoRootInverseData_row32))))) (.node 39 (.node 36 (.node 34 (.leaf twoRootInverseData_row33) (.node 35 (.leaf twoRootInverseData_row34) (.leaf twoRootInverseData_row35))) (.node 37 (.leaf twoRootInverseData_row36) (.node 38 (.leaf twoRootInverseData_row37) (.leaf twoRootInverseData_row38)))) (.node 42 (.node 40 (.leaf twoRootInverseData_row39) (.node 41 (.leaf twoRootInverseData_row40) (.leaf twoRootInverseData_row41))) (.node 43 (.leaf twoRootInverseData_row42) (.node 44 (.leaf twoRootInverseData_row43) (.leaf twoRootInverseData_row44)))))))

private def twoRootRoleData_row0 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 4) (.leaf 5)) (.node 7 (.leaf 6) (.leaf 7))))

private def twoRootRoleData_row1 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 3) (.leaf 2))) (.node 6 (.node 5 (.leaf 4) (.leaf 5)) (.node 7 (.leaf 7) (.leaf 6))))

private def twoRootRoleData_row2 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 0)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 4) (.leaf 5)) (.node 7 (.leaf 6) (.leaf 7))))

private def twoRootRoleData_row3 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 0)) (.node 3 (.leaf 3) (.leaf 2))) (.node 6 (.node 5 (.leaf 4) (.leaf 5)) (.node 7 (.leaf 7) (.leaf 6))))

private def twoRootRoleData_row4 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 5) (.leaf 4)) (.node 7 (.leaf 6) (.leaf 7))))

private def twoRootRoleData_row5 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 3) (.leaf 2))) (.node 6 (.node 5 (.leaf 5) (.leaf 4)) (.node 7 (.leaf 7) (.leaf 6))))

private def twoRootRoleData_row6 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 0)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 5) (.leaf 4)) (.node 7 (.leaf 6) (.leaf 7))))

private def twoRootRoleData_row7 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 0)) (.node 3 (.leaf 3) (.leaf 2))) (.node 6 (.node 5 (.leaf 5) (.leaf 4)) (.node 7 (.leaf 7) (.leaf 6))))

private def twoRootRoleData_row8 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 5)) (.node 3 (.leaf 6) (.leaf 7))) (.node 6 (.node 5 (.leaf 0) (.leaf 1)) (.node 7 (.leaf 2) (.leaf 3))))

private def twoRootRoleData_row9 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 5)) (.node 3 (.leaf 7) (.leaf 6))) (.node 6 (.node 5 (.leaf 0) (.leaf 1)) (.node 7 (.leaf 3) (.leaf 2))))

private def twoRootRoleData_row10 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 4)) (.node 3 (.leaf 6) (.leaf 7))) (.node 6 (.node 5 (.leaf 0) (.leaf 1)) (.node 7 (.leaf 2) (.leaf 3))))

private def twoRootRoleData_row11 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 4)) (.node 3 (.leaf 7) (.leaf 6))) (.node 6 (.node 5 (.leaf 0) (.leaf 1)) (.node 7 (.leaf 3) (.leaf 2))))

private def twoRootRoleData_row12 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 5)) (.node 3 (.leaf 6) (.leaf 7))) (.node 6 (.node 5 (.leaf 1) (.leaf 0)) (.node 7 (.leaf 2) (.leaf 3))))

private def twoRootRoleData_row13 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 5)) (.node 3 (.leaf 7) (.leaf 6))) (.node 6 (.node 5 (.leaf 1) (.leaf 0)) (.node 7 (.leaf 3) (.leaf 2))))

private def twoRootRoleData_row14 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 4)) (.node 3 (.leaf 6) (.leaf 7))) (.node 6 (.node 5 (.leaf 1) (.leaf 0)) (.node 7 (.leaf 2) (.leaf 3))))

private def twoRootRoleData_row15 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 4)) (.node 3 (.leaf 7) (.leaf 6))) (.node 6 (.node 5 (.leaf 1) (.leaf 0)) (.node 7 (.leaf 3) (.leaf 2))))

def twoRootRoleData : LookupTree (LookupTree Nat) :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf twoRootRoleData_row0) (.leaf twoRootRoleData_row1)) (.node 3 (.leaf twoRootRoleData_row2) (.leaf twoRootRoleData_row3))) (.node 6 (.node 5 (.leaf twoRootRoleData_row4) (.leaf twoRootRoleData_row5)) (.node 7 (.leaf twoRootRoleData_row6) (.leaf twoRootRoleData_row7)))) (.node 12 (.node 10 (.node 9 (.leaf twoRootRoleData_row8) (.leaf twoRootRoleData_row9)) (.node 11 (.leaf twoRootRoleData_row10) (.leaf twoRootRoleData_row11))) (.node 14 (.node 13 (.leaf twoRootRoleData_row12) (.leaf twoRootRoleData_row13)) (.node 15 (.leaf twoRootRoleData_row14) (.leaf twoRootRoleData_row15)))))

private def twoRootCanonicalData_row0 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 4) (.leaf 10))) (.node 6 (.node 5 (.leaf 2) (.leaf 3)) (.node 7 (.leaf 9) (.leaf 15))))

private def twoRootCanonicalData_row1 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 2)) (.node 3 (.leaf 5) (.leaf 11))) (.node 6 (.node 5 (.leaf 1) (.leaf 3)) (.node 7 (.leaf 8) (.leaf 14))))

private def twoRootCanonicalData_row2 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 3)) (.node 3 (.leaf 6) (.leaf 12))) (.node 6 (.node 5 (.leaf 1) (.leaf 2)) (.node 7 (.leaf 7) (.leaf 13))))

private def twoRootCanonicalData_row3 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 4)) (.node 3 (.leaf 1) (.leaf 10))) (.node 6 (.node 5 (.leaf 5) (.leaf 6)) (.node 7 (.leaf 9) (.leaf 18))))

private def twoRootCanonicalData_row4 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 5)) (.node 3 (.leaf 2) (.leaf 11))) (.node 6 (.node 5 (.leaf 4) (.leaf 6)) (.node 7 (.leaf 8) (.leaf 17))))

private def twoRootCanonicalData_row5 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 6)) (.node 3 (.leaf 3) (.leaf 12))) (.node 6 (.node 5 (.leaf 4) (.leaf 5)) (.node 7 (.leaf 7) (.leaf 16))))

private def twoRootCanonicalData_row6 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 4)) (.node 3 (.leaf 0) (.leaf 10))) (.node 6 (.node 5 (.leaf 7) (.leaf 8)) (.node 7 (.leaf 9) (.leaf 19))))

private def twoRootCanonicalData_row7 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 7)) (.node 3 (.leaf 2) (.leaf 13))) (.node 6 (.node 5 (.leaf 4) (.leaf 8)) (.node 7 (.leaf 6) (.leaf 17))))

private def twoRootCanonicalData_row8 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 8)) (.node 3 (.leaf 3) (.leaf 14))) (.node 6 (.node 5 (.leaf 4) (.leaf 7)) (.node 7 (.leaf 5) (.leaf 16))))

private def twoRootCanonicalData_row9 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 5)) (.node 3 (.leaf 0) (.leaf 11))) (.node 6 (.node 5 (.leaf 7) (.leaf 9)) (.node 7 (.leaf 8) (.leaf 19))))

private def twoRootCanonicalData_row10 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 7)) (.node 3 (.leaf 1) (.leaf 13))) (.node 6 (.node 5 (.leaf 5) (.leaf 9)) (.node 7 (.leaf 6) (.leaf 18))))

private def twoRootCanonicalData_row11 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 9)) (.node 3 (.leaf 3) (.leaf 15))) (.node 6 (.node 5 (.leaf 5) (.leaf 7)) (.node 7 (.leaf 4) (.leaf 16))))

private def twoRootCanonicalData_row12 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 6)) (.node 3 (.leaf 0) (.leaf 12))) (.node 6 (.node 5 (.leaf 8) (.leaf 9)) (.node 7 (.leaf 7) (.leaf 19))))

private def twoRootCanonicalData_row13 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 8)) (.node 3 (.leaf 1) (.leaf 14))) (.node 6 (.node 5 (.leaf 6) (.leaf 9)) (.node 7 (.leaf 5) (.leaf 18))))

private def twoRootCanonicalData_row14 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 9)) (.node 3 (.leaf 2) (.leaf 15))) (.node 6 (.node 5 (.leaf 6) (.leaf 8)) (.node 7 (.leaf 4) (.leaf 17))))

private def twoRootCanonicalData_row15 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 10)) (.node 3 (.leaf 1) (.leaf 4))) (.node 6 (.node 5 (.leaf 11) (.leaf 12)) (.node 7 (.leaf 15) (.leaf 18))))

private def twoRootCanonicalData_row16 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 11)) (.node 3 (.leaf 2) (.leaf 5))) (.node 6 (.node 5 (.leaf 10) (.leaf 12)) (.node 7 (.leaf 14) (.leaf 17))))

private def twoRootCanonicalData_row17 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 12)) (.node 3 (.leaf 3) (.leaf 6))) (.node 6 (.node 5 (.leaf 10) (.leaf 11)) (.node 7 (.leaf 13) (.leaf 16))))

private def twoRootCanonicalData_row18 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 10)) (.node 3 (.leaf 0) (.leaf 4))) (.node 6 (.node 5 (.leaf 13) (.leaf 14)) (.node 7 (.leaf 15) (.leaf 19))))

private def twoRootCanonicalData_row19 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 13)) (.node 3 (.leaf 2) (.leaf 7))) (.node 6 (.node 5 (.leaf 10) (.leaf 14)) (.node 7 (.leaf 12) (.leaf 17))))

private def twoRootCanonicalData_row20 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 1) (.leaf 14)) (.node 3 (.leaf 3) (.leaf 8))) (.node 6 (.node 5 (.leaf 10) (.leaf 13)) (.node 7 (.leaf 11) (.leaf 16))))

private def twoRootCanonicalData_row21 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 11)) (.node 3 (.leaf 0) (.leaf 5))) (.node 6 (.node 5 (.leaf 13) (.leaf 15)) (.node 7 (.leaf 14) (.leaf 19))))

private def twoRootCanonicalData_row22 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 13)) (.node 3 (.leaf 1) (.leaf 7))) (.node 6 (.node 5 (.leaf 11) (.leaf 15)) (.node 7 (.leaf 12) (.leaf 18))))

private def twoRootCanonicalData_row23 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 2) (.leaf 15)) (.node 3 (.leaf 3) (.leaf 9))) (.node 6 (.node 5 (.leaf 11) (.leaf 13)) (.node 7 (.leaf 10) (.leaf 16))))

private def twoRootCanonicalData_row24 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 12)) (.node 3 (.leaf 0) (.leaf 6))) (.node 6 (.node 5 (.leaf 14) (.leaf 15)) (.node 7 (.leaf 13) (.leaf 19))))

private def twoRootCanonicalData_row25 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 14)) (.node 3 (.leaf 1) (.leaf 8))) (.node 6 (.node 5 (.leaf 12) (.leaf 15)) (.node 7 (.leaf 11) (.leaf 18))))

private def twoRootCanonicalData_row26 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 3) (.leaf 15)) (.node 3 (.leaf 2) (.leaf 9))) (.node 6 (.node 5 (.leaf 12) (.leaf 14)) (.node 7 (.leaf 10) (.leaf 17))))

private def twoRootCanonicalData_row27 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 10)) (.node 3 (.leaf 0) (.leaf 1))) (.node 6 (.node 5 (.leaf 16) (.leaf 17)) (.node 7 (.leaf 18) (.leaf 19))))

private def twoRootCanonicalData_row28 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 16)) (.node 3 (.leaf 5) (.leaf 7))) (.node 6 (.node 5 (.leaf 10) (.leaf 17)) (.node 7 (.leaf 12) (.leaf 14))))

private def twoRootCanonicalData_row29 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 4) (.leaf 17)) (.node 3 (.leaf 6) (.leaf 8))) (.node 6 (.node 5 (.leaf 10) (.leaf 16)) (.node 7 (.leaf 11) (.leaf 13))))

private def twoRootCanonicalData_row30 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 11)) (.node 3 (.leaf 0) (.leaf 2))) (.node 6 (.node 5 (.leaf 16) (.leaf 18)) (.node 7 (.leaf 17) (.leaf 19))))

private def twoRootCanonicalData_row31 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 16)) (.node 3 (.leaf 4) (.leaf 7))) (.node 6 (.node 5 (.leaf 11) (.leaf 18)) (.node 7 (.leaf 12) (.leaf 15))))

private def twoRootCanonicalData_row32 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 5) (.leaf 18)) (.node 3 (.leaf 6) (.leaf 9))) (.node 6 (.node 5 (.leaf 11) (.leaf 16)) (.node 7 (.leaf 10) (.leaf 13))))

private def twoRootCanonicalData_row33 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 6) (.leaf 12)) (.node 3 (.leaf 0) (.leaf 3))) (.node 6 (.node 5 (.leaf 17) (.leaf 18)) (.node 7 (.leaf 16) (.leaf 19))))

private def twoRootCanonicalData_row34 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 6) (.leaf 17)) (.node 3 (.leaf 4) (.leaf 8))) (.node 6 (.node 5 (.leaf 12) (.leaf 18)) (.node 7 (.leaf 11) (.leaf 15))))

private def twoRootCanonicalData_row35 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 6) (.leaf 18)) (.node 3 (.leaf 5) (.leaf 9))) (.node 6 (.node 5 (.leaf 12) (.leaf 17)) (.node 7 (.leaf 10) (.leaf 14))))

private def twoRootCanonicalData_row36 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 7) (.leaf 13)) (.node 3 (.leaf 1) (.leaf 2))) (.node 6 (.node 5 (.leaf 16) (.leaf 19)) (.node 7 (.leaf 17) (.leaf 18))))

private def twoRootCanonicalData_row37 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 7) (.leaf 16)) (.node 3 (.leaf 4) (.leaf 5))) (.node 6 (.node 5 (.leaf 13) (.leaf 19)) (.node 7 (.leaf 14) (.leaf 15))))

private def twoRootCanonicalData_row38 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 7) (.leaf 19)) (.node 3 (.leaf 8) (.leaf 9))) (.node 6 (.node 5 (.leaf 13) (.leaf 16)) (.node 7 (.leaf 10) (.leaf 11))))

private def twoRootCanonicalData_row39 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 8) (.leaf 14)) (.node 3 (.leaf 1) (.leaf 3))) (.node 6 (.node 5 (.leaf 17) (.leaf 19)) (.node 7 (.leaf 16) (.leaf 18))))

private def twoRootCanonicalData_row40 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 8) (.leaf 17)) (.node 3 (.leaf 4) (.leaf 6))) (.node 6 (.node 5 (.leaf 14) (.leaf 19)) (.node 7 (.leaf 13) (.leaf 15))))

private def twoRootCanonicalData_row41 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 8) (.leaf 19)) (.node 3 (.leaf 7) (.leaf 9))) (.node 6 (.node 5 (.leaf 14) (.leaf 17)) (.node 7 (.leaf 10) (.leaf 12))))

private def twoRootCanonicalData_row42 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 9) (.leaf 15)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 18) (.leaf 19)) (.node 7 (.leaf 16) (.leaf 17))))

private def twoRootCanonicalData_row43 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 9) (.leaf 18)) (.node 3 (.leaf 5) (.leaf 6))) (.node 6 (.node 5 (.leaf 15) (.leaf 19)) (.node 7 (.leaf 13) (.leaf 14))))

private def twoRootCanonicalData_row44 : LookupTree Nat :=
  (.node 4 (.node 2 (.node 1 (.leaf 9) (.leaf 19)) (.node 3 (.leaf 7) (.leaf 8))) (.node 6 (.node 5 (.leaf 15) (.leaf 18)) (.node 7 (.leaf 11) (.leaf 12))))

def twoRootCanonicalData : LookupTree (LookupTree Nat) :=
  (.node 22 (.node 11 (.node 5 (.node 2 (.node 1 (.leaf twoRootCanonicalData_row0) (.leaf twoRootCanonicalData_row1)) (.node 3 (.leaf twoRootCanonicalData_row2) (.node 4 (.leaf twoRootCanonicalData_row3) (.leaf twoRootCanonicalData_row4)))) (.node 8 (.node 6 (.leaf twoRootCanonicalData_row5) (.node 7 (.leaf twoRootCanonicalData_row6) (.leaf twoRootCanonicalData_row7))) (.node 9 (.leaf twoRootCanonicalData_row8) (.node 10 (.leaf twoRootCanonicalData_row9) (.leaf twoRootCanonicalData_row10))))) (.node 16 (.node 13 (.node 12 (.leaf twoRootCanonicalData_row11) (.leaf twoRootCanonicalData_row12)) (.node 14 (.leaf twoRootCanonicalData_row13) (.node 15 (.leaf twoRootCanonicalData_row14) (.leaf twoRootCanonicalData_row15)))) (.node 19 (.node 17 (.leaf twoRootCanonicalData_row16) (.node 18 (.leaf twoRootCanonicalData_row17) (.leaf twoRootCanonicalData_row18))) (.node 20 (.leaf twoRootCanonicalData_row19) (.node 21 (.leaf twoRootCanonicalData_row20) (.leaf twoRootCanonicalData_row21)))))) (.node 33 (.node 27 (.node 24 (.node 23 (.leaf twoRootCanonicalData_row22) (.leaf twoRootCanonicalData_row23)) (.node 25 (.leaf twoRootCanonicalData_row24) (.node 26 (.leaf twoRootCanonicalData_row25) (.leaf twoRootCanonicalData_row26)))) (.node 30 (.node 28 (.leaf twoRootCanonicalData_row27) (.node 29 (.leaf twoRootCanonicalData_row28) (.leaf twoRootCanonicalData_row29))) (.node 31 (.leaf twoRootCanonicalData_row30) (.node 32 (.leaf twoRootCanonicalData_row31) (.leaf twoRootCanonicalData_row32))))) (.node 39 (.node 36 (.node 34 (.leaf twoRootCanonicalData_row33) (.node 35 (.leaf twoRootCanonicalData_row34) (.leaf twoRootCanonicalData_row35))) (.node 37 (.leaf twoRootCanonicalData_row36) (.node 38 (.leaf twoRootCanonicalData_row37) (.leaf twoRootCanonicalData_row38)))) (.node 42 (.node 40 (.leaf twoRootCanonicalData_row39) (.node 41 (.leaf twoRootCanonicalData_row40) (.leaf twoRootCanonicalData_row41))) (.node 43 (.leaf twoRootCanonicalData_row42) (.node 44 (.leaf twoRootCanonicalData_row43) (.leaf twoRootCanonicalData_row44)))))))

def twoRootCode (p : Fin 720) : Nat :=
  (twoRootCodeData.get (p.val / 16)).get (p.val % 16)

def twoRootClass (p : Fin 720) : Fin 45 :=
  ⟨twoRootCode p / 16 % 45, Nat.mod_lt _ (by decide)⟩

def twoRootSymmetry (p : Fin 720) : Fin 16 :=
  ⟨twoRootCode p % 16, Nat.mod_lt _ (by decide)⟩

def twoRootUnclass (c : Fin 45) (s : Fin 16) : Fin 720 :=
  treeFinEntry twoRootInverseData (by decide) c s

def twoRootRole (s : Fin 16) (k : Fin 8) : Fin 8 :=
  treeFinEntry twoRootRoleData (by decide) s k

def twoRootCanonicalIndex (c : Fin 45) (k : Fin 8) : Fin 20 :=
  treeFinEntry twoRootCanonicalData (by decide) c k

end SingleSpectrum.C5Certificate
