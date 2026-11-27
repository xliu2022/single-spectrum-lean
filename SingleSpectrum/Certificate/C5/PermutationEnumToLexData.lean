/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import SingleSpectrum.Certificate.C5.RawTables

/-! # Positions of the Mathlib permutations in the stored witness table

This data table carries no correspondence assumption. The proof module checks
the six vertex images for every one of its 720 entries before using it.
-/

@[expose] public section

set_option maxRecDepth 32768

namespace SingleSpectrum.C5Certificate

private def enumToLexChunk0 : LookupTree Nat :=
  (.node 8 (.node 4 (.node 2 (.node 1 (.leaf 0) (.leaf 1)) (.node 3 (.leaf 2) (.leaf 3))) (.node 6 (.node 5 (.leaf 5) (.leaf 4)) (.node 7 (.leaf 6) (.leaf 7)))) (.node 12 (.node 10 (.node 9 (.leaf 8) (.leaf 9)) (.node 11 (.leaf 11) (.leaf 10))) (.node 14 (.node 13 (.leaf 14) (.leaf 15)) (.node 15 (.leaf 12) (.leaf 13)))))

private def enumToLexChunk1 : LookupTree Nat :=
  (.node 24 (.node 20 (.node 18 (.node 17 (.leaf 16) (.leaf 17)) (.node 19 (.leaf 21) (.leaf 20))) (.node 22 (.node 21 (.leaf 23) (.leaf 22)) (.node 23 (.leaf 19) (.leaf 18)))) (.node 28 (.node 26 (.node 25 (.leaf 24) (.leaf 25)) (.node 27 (.leaf 26) (.leaf 27))) (.node 30 (.node 29 (.leaf 29) (.leaf 28)) (.node 31 (.leaf 30) (.leaf 31)))))

private def enumToLexChunk2 : LookupTree Nat :=
  (.node 40 (.node 36 (.node 34 (.node 33 (.leaf 32) (.leaf 33)) (.node 35 (.leaf 35) (.leaf 34))) (.node 38 (.node 37 (.leaf 38) (.leaf 39)) (.node 39 (.leaf 36) (.leaf 37)))) (.node 44 (.node 42 (.node 41 (.leaf 40) (.leaf 41)) (.node 43 (.leaf 45) (.leaf 44))) (.node 46 (.node 45 (.leaf 47) (.leaf 46)) (.node 47 (.leaf 43) (.leaf 42)))))

private def enumToLexChunk3 : LookupTree Nat :=
  (.node 56 (.node 52 (.node 50 (.node 49 (.leaf 54) (.leaf 55)) (.node 51 (.leaf 56) (.leaf 57))) (.node 54 (.node 53 (.leaf 59) (.leaf 58)) (.node 55 (.leaf 48) (.leaf 49)))) (.node 60 (.node 58 (.node 57 (.leaf 50) (.leaf 51)) (.node 59 (.leaf 53) (.leaf 52))) (.node 62 (.node 61 (.leaf 60) (.leaf 61)) (.node 63 (.leaf 62) (.leaf 63)))))

private def enumToLexChunk4 : LookupTree Nat :=
  (.node 72 (.node 68 (.node 66 (.node 65 (.leaf 65) (.leaf 64)) (.node 67 (.leaf 67) (.leaf 66))) (.node 70 (.node 69 (.leaf 70) (.leaf 71)) (.node 71 (.leaf 69) (.leaf 68)))) (.node 76 (.node 74 (.node 73 (.leaf 80) (.leaf 81)) (.node 75 (.leaf 78) (.leaf 79))) (.node 78 (.node 77 (.leaf 82) (.leaf 83)) (.node 79 (.leaf 86) (.leaf 87)))))

private def enumToLexChunk5 : LookupTree Nat :=
  (.node 88 (.node 84 (.node 82 (.node 81 (.leaf 84) (.leaf 85)) (.node 83 (.leaf 88) (.leaf 89))) (.node 86 (.node 85 (.leaf 74) (.leaf 75)) (.node 87 (.leaf 72) (.leaf 73)))) (.node 92 (.node 90 (.node 89 (.leaf 76) (.leaf 77)) (.node 91 (.leaf 94) (.leaf 95))) (.node 94 (.node 93 (.leaf 91) (.leaf 90)) (.node 95 (.leaf 92) (.leaf 93)))))

private def enumToLexChunk6 : LookupTree Nat :=
  (.node 104 (.node 100 (.node 98 (.node 97 (.leaf 105) (.leaf 104)) (.node 99 (.leaf 107) (.leaf 106))) (.node 102 (.node 101 (.leaf 103) (.leaf 102)) (.node 103 (.leaf 111) (.leaf 110)))) (.node 108 (.node 106 (.node 105 (.leaf 113) (.leaf 112)) (.node 107 (.leaf 109) (.leaf 108))) (.node 110 (.node 109 (.leaf 119) (.leaf 118)) (.node 111 (.leaf 117) (.leaf 116)))))

private def enumToLexChunk7 : LookupTree Nat :=
  (.node 120 (.node 116 (.node 114 (.node 113 (.leaf 114) (.leaf 115)) (.node 115 (.leaf 99) (.leaf 98))) (.node 118 (.node 117 (.leaf 101) (.leaf 100)) (.node 119 (.leaf 97) (.leaf 96)))) (.node 124 (.node 122 (.node 121 (.leaf 120) (.leaf 121)) (.node 123 (.leaf 122) (.leaf 123))) (.node 126 (.node 125 (.leaf 125) (.leaf 124)) (.node 127 (.leaf 126) (.leaf 127)))))

private def enumToLexChunk8 : LookupTree Nat :=
  (.node 136 (.node 132 (.node 130 (.node 129 (.leaf 128) (.leaf 129)) (.node 131 (.leaf 131) (.leaf 130))) (.node 134 (.node 133 (.leaf 134) (.leaf 135)) (.node 135 (.leaf 132) (.leaf 133)))) (.node 140 (.node 138 (.node 137 (.leaf 136) (.leaf 137)) (.node 139 (.leaf 141) (.leaf 140))) (.node 142 (.node 141 (.leaf 143) (.leaf 142)) (.node 143 (.leaf 139) (.leaf 138)))))

private def enumToLexChunk9 : LookupTree Nat :=
  (.node 152 (.node 148 (.node 146 (.node 145 (.leaf 144) (.leaf 145)) (.node 147 (.leaf 146) (.leaf 147))) (.node 150 (.node 149 (.leaf 149) (.leaf 148)) (.node 151 (.leaf 150) (.leaf 151)))) (.node 156 (.node 154 (.node 153 (.leaf 152) (.leaf 153)) (.node 155 (.leaf 155) (.leaf 154))) (.node 158 (.node 157 (.leaf 158) (.leaf 159)) (.node 159 (.leaf 156) (.leaf 157)))))

private def enumToLexChunk10 : LookupTree Nat :=
  (.node 168 (.node 164 (.node 162 (.node 161 (.leaf 160) (.leaf 161)) (.node 163 (.leaf 165) (.leaf 164))) (.node 166 (.node 165 (.leaf 167) (.leaf 166)) (.node 167 (.leaf 163) (.leaf 162)))) (.node 172 (.node 170 (.node 169 (.leaf 174) (.leaf 175)) (.node 171 (.leaf 176) (.leaf 177))) (.node 174 (.node 173 (.leaf 179) (.leaf 178)) (.node 175 (.leaf 168) (.leaf 169)))))

private def enumToLexChunk11 : LookupTree Nat :=
  (.node 184 (.node 180 (.node 178 (.node 177 (.leaf 170) (.leaf 171)) (.node 179 (.leaf 173) (.leaf 172))) (.node 182 (.node 181 (.leaf 180) (.leaf 181)) (.node 183 (.leaf 182) (.leaf 183)))) (.node 188 (.node 186 (.node 185 (.leaf 185) (.leaf 184)) (.node 187 (.leaf 187) (.leaf 186))) (.node 190 (.node 189 (.leaf 190) (.leaf 191)) (.node 191 (.leaf 189) (.leaf 188)))))

private def enumToLexChunk12 : LookupTree Nat :=
  (.node 200 (.node 196 (.node 194 (.node 193 (.leaf 200) (.leaf 201)) (.node 195 (.leaf 198) (.leaf 199))) (.node 198 (.node 197 (.leaf 202) (.leaf 203)) (.node 199 (.leaf 206) (.leaf 207)))) (.node 204 (.node 202 (.node 201 (.leaf 204) (.leaf 205)) (.node 203 (.leaf 208) (.leaf 209))) (.node 206 (.node 205 (.leaf 194) (.leaf 195)) (.node 207 (.leaf 192) (.leaf 193)))))

private def enumToLexChunk13 : LookupTree Nat :=
  (.node 216 (.node 212 (.node 210 (.node 209 (.leaf 196) (.leaf 197)) (.node 211 (.leaf 214) (.leaf 215))) (.node 214 (.node 213 (.leaf 211) (.leaf 210)) (.node 215 (.leaf 212) (.leaf 213)))) (.node 220 (.node 218 (.node 217 (.leaf 225) (.leaf 224)) (.node 219 (.leaf 227) (.leaf 226))) (.node 222 (.node 221 (.leaf 223) (.leaf 222)) (.node 223 (.leaf 231) (.leaf 230)))))

private def enumToLexChunk14 : LookupTree Nat :=
  (.node 232 (.node 228 (.node 226 (.node 225 (.leaf 233) (.leaf 232)) (.node 227 (.leaf 229) (.leaf 228))) (.node 230 (.node 229 (.leaf 239) (.leaf 238)) (.node 231 (.leaf 237) (.leaf 236)))) (.node 236 (.node 234 (.node 233 (.leaf 234) (.leaf 235)) (.node 235 (.leaf 219) (.leaf 218))) (.node 238 (.node 237 (.leaf 221) (.leaf 220)) (.node 239 (.leaf 217) (.leaf 216)))))

private def enumToLexChunk15 : LookupTree Nat :=
  (.node 248 (.node 244 (.node 242 (.node 241 (.leaf 264) (.leaf 265)) (.node 243 (.leaf 266) (.leaf 267))) (.node 246 (.node 245 (.leaf 269) (.leaf 268)) (.node 247 (.leaf 270) (.leaf 271)))) (.node 252 (.node 250 (.node 249 (.leaf 272) (.leaf 273)) (.node 251 (.leaf 275) (.leaf 274))) (.node 254 (.node 253 (.leaf 278) (.leaf 279)) (.node 255 (.leaf 276) (.leaf 277)))))

private def enumToLexChunk16 : LookupTree Nat :=
  (.node 264 (.node 260 (.node 258 (.node 257 (.leaf 280) (.leaf 281)) (.node 259 (.leaf 285) (.leaf 284))) (.node 262 (.node 261 (.leaf 287) (.leaf 286)) (.node 263 (.leaf 283) (.leaf 282)))) (.node 268 (.node 266 (.node 265 (.leaf 240) (.leaf 241)) (.node 267 (.leaf 242) (.leaf 243))) (.node 270 (.node 269 (.leaf 245) (.leaf 244)) (.node 271 (.leaf 246) (.leaf 247)))))

private def enumToLexChunk17 : LookupTree Nat :=
  (.node 280 (.node 276 (.node 274 (.node 273 (.leaf 248) (.leaf 249)) (.node 275 (.leaf 251) (.leaf 250))) (.node 278 (.node 277 (.leaf 254) (.leaf 255)) (.node 279 (.leaf 252) (.leaf 253)))) (.node 284 (.node 282 (.node 281 (.leaf 256) (.leaf 257)) (.node 283 (.leaf 261) (.leaf 260))) (.node 286 (.node 285 (.leaf 263) (.leaf 262)) (.node 287 (.leaf 259) (.leaf 258)))))

private def enumToLexChunk18 : LookupTree Nat :=
  (.node 296 (.node 292 (.node 290 (.node 289 (.leaf 288) (.leaf 289)) (.node 291 (.leaf 290) (.leaf 291))) (.node 294 (.node 293 (.leaf 293) (.leaf 292)) (.node 295 (.leaf 294) (.leaf 295)))) (.node 300 (.node 298 (.node 297 (.leaf 296) (.leaf 297)) (.node 299 (.leaf 299) (.leaf 298))) (.node 302 (.node 301 (.leaf 302) (.leaf 303)) (.node 303 (.leaf 300) (.leaf 301)))))

private def enumToLexChunk19 : LookupTree Nat :=
  (.node 312 (.node 308 (.node 306 (.node 305 (.leaf 304) (.leaf 305)) (.node 307 (.leaf 309) (.leaf 308))) (.node 310 (.node 309 (.leaf 311) (.leaf 310)) (.node 311 (.leaf 307) (.leaf 306)))) (.node 316 (.node 314 (.node 313 (.leaf 314) (.leaf 315)) (.node 315 (.leaf 312) (.leaf 313))) (.node 318 (.node 317 (.leaf 316) (.leaf 317)) (.node 319 (.leaf 324) (.leaf 325)))))

private def enumToLexChunk20 : LookupTree Nat :=
  (.node 328 (.node 324 (.node 322 (.node 321 (.leaf 326) (.leaf 327)) (.node 323 (.leaf 329) (.leaf 328))) (.node 326 (.node 325 (.leaf 320) (.leaf 321)) (.node 327 (.leaf 318) (.leaf 319)))) (.node 332 (.node 330 (.node 329 (.leaf 322) (.leaf 323)) (.node 331 (.leaf 335) (.leaf 334))) (.node 334 (.node 333 (.leaf 333) (.leaf 332)) (.node 335 (.leaf 330) (.leaf 331)))))

private def enumToLexChunk21 : LookupTree Nat :=
  (.node 344 (.node 340 (.node 338 (.node 337 (.leaf 339) (.leaf 338)) (.node 339 (.leaf 341) (.leaf 340))) (.node 342 (.node 341 (.leaf 337) (.leaf 336)) (.node 343 (.leaf 349) (.leaf 348)))) (.node 348 (.node 346 (.node 345 (.leaf 352) (.leaf 353)) (.node 347 (.leaf 351) (.leaf 350))) (.node 350 (.node 349 (.leaf 358) (.leaf 359)) (.node 351 (.leaf 355) (.leaf 354)))))

private def enumToLexChunk22 : LookupTree Nat :=
  (.node 360 (.node 356 (.node 354 (.node 353 (.leaf 356) (.leaf 357)) (.node 355 (.leaf 345) (.leaf 344))) (.node 358 (.node 357 (.leaf 347) (.leaf 346)) (.node 359 (.leaf 343) (.leaf 342)))) (.node 364 (.node 362 (.node 361 (.leaf 390) (.leaf 391)) (.node 363 (.leaf 392) (.leaf 393))) (.node 366 (.node 365 (.leaf 395) (.leaf 394)) (.node 367 (.leaf 384) (.leaf 385)))))

private def enumToLexChunk23 : LookupTree Nat :=
  (.node 376 (.node 372 (.node 370 (.node 369 (.leaf 386) (.leaf 387)) (.node 371 (.leaf 389) (.leaf 388))) (.node 374 (.node 373 (.leaf 396) (.leaf 397)) (.node 375 (.leaf 398) (.leaf 399)))) (.node 380 (.node 378 (.node 377 (.leaf 401) (.leaf 400)) (.node 379 (.leaf 403) (.leaf 402))) (.node 382 (.node 381 (.leaf 406) (.leaf 407)) (.node 383 (.leaf 405) (.leaf 404)))))

private def enumToLexChunk24 : LookupTree Nat :=
  (.node 392 (.node 388 (.node 386 (.node 385 (.leaf 414) (.leaf 415)) (.node 387 (.leaf 416) (.leaf 417))) (.node 390 (.node 389 (.leaf 419) (.leaf 418)) (.node 391 (.leaf 408) (.leaf 409)))) (.node 396 (.node 394 (.node 393 (.leaf 410) (.leaf 411)) (.node 395 (.leaf 413) (.leaf 412))) (.node 398 (.node 397 (.leaf 420) (.leaf 421)) (.node 399 (.leaf 422) (.leaf 423)))))

private def enumToLexChunk25 : LookupTree Nat :=
  (.node 408 (.node 404 (.node 402 (.node 401 (.leaf 425) (.leaf 424)) (.node 403 (.leaf 427) (.leaf 426))) (.node 406 (.node 405 (.leaf 430) (.leaf 431)) (.node 407 (.leaf 429) (.leaf 428)))) (.node 412 (.node 410 (.node 409 (.leaf 366) (.leaf 367)) (.node 411 (.leaf 368) (.leaf 369))) (.node 414 (.node 413 (.leaf 371) (.leaf 370)) (.node 415 (.leaf 360) (.leaf 361)))))

private def enumToLexChunk26 : LookupTree Nat :=
  (.node 424 (.node 420 (.node 418 (.node 417 (.leaf 362) (.leaf 363)) (.node 419 (.leaf 365) (.leaf 364))) (.node 422 (.node 421 (.leaf 372) (.leaf 373)) (.node 423 (.leaf 374) (.leaf 375)))) (.node 428 (.node 426 (.node 425 (.leaf 377) (.leaf 376)) (.node 427 (.leaf 379) (.leaf 378))) (.node 430 (.node 429 (.leaf 382) (.leaf 383)) (.node 431 (.leaf 381) (.leaf 380)))))

private def enumToLexChunk27 : LookupTree Nat :=
  (.node 440 (.node 436 (.node 434 (.node 433 (.leaf 444) (.leaf 445)) (.node 435 (.leaf 446) (.leaf 447))) (.node 438 (.node 437 (.leaf 449) (.leaf 448)) (.node 439 (.leaf 434) (.leaf 435)))) (.node 444 (.node 442 (.node 441 (.leaf 432) (.leaf 433)) (.node 443 (.leaf 436) (.leaf 437))) (.node 446 (.node 445 (.leaf 438) (.leaf 439)) (.node 447 (.leaf 440) (.leaf 441)))))

private def enumToLexChunk28 : LookupTree Nat :=
  (.node 456 (.node 452 (.node 450 (.node 449 (.leaf 443) (.leaf 442)) (.node 451 (.leaf 450) (.leaf 451))) (.node 454 (.node 453 (.leaf 452) (.leaf 453)) (.node 455 (.leaf 455) (.leaf 454)))) (.node 460 (.node 458 (.node 457 (.leaf 469) (.leaf 468)) (.node 459 (.leaf 472) (.leaf 473))) (.node 462 (.node 461 (.leaf 471) (.leaf 470)) (.node 463 (.leaf 459) (.leaf 458)))))

private def enumToLexChunk29 : LookupTree Nat :=
  (.node 472 (.node 468 (.node 466 (.node 465 (.leaf 461) (.leaf 460)) (.node 467 (.leaf 457) (.leaf 456))) (.node 470 (.node 469 (.leaf 475) (.leaf 474)) (.node 471 (.leaf 478) (.leaf 479)))) (.node 476 (.node 474 (.node 473 (.leaf 477) (.leaf 476)) (.node 475 (.leaf 463) (.leaf 462))) (.node 478 (.node 477 (.leaf 466) (.leaf 467)) (.node 479 (.leaf 465) (.leaf 464)))))

private def enumToLexChunk30 : LookupTree Nat :=
  (.node 488 (.node 484 (.node 482 (.node 481 (.leaf 512) (.leaf 513)) (.node 483 (.leaf 510) (.leaf 511))) (.node 486 (.node 485 (.leaf 514) (.leaf 515)) (.node 487 (.leaf 518) (.leaf 519)))) (.node 492 (.node 490 (.node 489 (.leaf 516) (.leaf 517)) (.node 491 (.leaf 520) (.leaf 521))) (.node 494 (.node 493 (.leaf 506) (.leaf 507)) (.node 495 (.leaf 504) (.leaf 505)))))

private def enumToLexChunk31 : LookupTree Nat :=
  (.node 504 (.node 500 (.node 498 (.node 497 (.leaf 508) (.leaf 509)) (.node 499 (.leaf 526) (.leaf 527))) (.node 502 (.node 501 (.leaf 523) (.leaf 522)) (.node 503 (.leaf 524) (.leaf 525)))) (.node 508 (.node 506 (.node 505 (.leaf 536) (.leaf 537)) (.node 507 (.leaf 534) (.leaf 535))) (.node 510 (.node 509 (.leaf 538) (.leaf 539)) (.node 511 (.leaf 542) (.leaf 543)))))

private def enumToLexChunk32 : LookupTree Nat :=
  (.node 520 (.node 516 (.node 514 (.node 513 (.leaf 540) (.leaf 541)) (.node 515 (.leaf 544) (.leaf 545))) (.node 518 (.node 517 (.leaf 530) (.leaf 531)) (.node 519 (.leaf 528) (.leaf 529)))) (.node 524 (.node 522 (.node 521 (.leaf 532) (.leaf 533)) (.node 523 (.leaf 550) (.leaf 551))) (.node 526 (.node 525 (.leaf 547) (.leaf 546)) (.node 527 (.leaf 548) (.leaf 549)))))

private def enumToLexChunk33 : LookupTree Nat :=
  (.node 536 (.node 532 (.node 530 (.node 529 (.leaf 566) (.leaf 567)) (.node 531 (.leaf 564) (.leaf 565))) (.node 534 (.node 533 (.leaf 568) (.leaf 569)) (.node 535 (.leaf 560) (.leaf 561)))) (.node 540 (.node 538 (.node 537 (.leaf 558) (.leaf 559)) (.node 539 (.leaf 562) (.leaf 563))) (.node 542 (.node 541 (.leaf 552) (.leaf 553)) (.node 543 (.leaf 554) (.leaf 555)))))

private def enumToLexChunk34 : LookupTree Nat :=
  (.node 552 (.node 548 (.node 546 (.node 545 (.leaf 557) (.leaf 556)) (.node 547 (.leaf 572) (.leaf 573))) (.node 550 (.node 549 (.leaf 570) (.leaf 571)) (.node 551 (.leaf 574) (.leaf 575)))) (.node 556 (.node 554 (.node 553 (.leaf 488) (.leaf 489)) (.node 555 (.leaf 486) (.leaf 487))) (.node 558 (.node 557 (.leaf 490) (.leaf 491)) (.node 559 (.leaf 494) (.leaf 495)))))

private def enumToLexChunk35 : LookupTree Nat :=
  (.node 568 (.node 564 (.node 562 (.node 561 (.leaf 492) (.leaf 493)) (.node 563 (.leaf 496) (.leaf 497))) (.node 566 (.node 565 (.leaf 482) (.leaf 483)) (.node 567 (.leaf 480) (.leaf 481)))) (.node 572 (.node 570 (.node 569 (.leaf 484) (.leaf 485)) (.node 571 (.leaf 502) (.leaf 503))) (.node 574 (.node 573 (.leaf 499) (.leaf 498)) (.node 575 (.leaf 500) (.leaf 501)))))

private def enumToLexChunk36 : LookupTree Nat :=
  (.node 584 (.node 580 (.node 578 (.node 577 (.leaf 592) (.leaf 593)) (.node 579 (.leaf 589) (.leaf 588))) (.node 582 (.node 581 (.leaf 590) (.leaf 591)) (.node 583 (.leaf 598) (.leaf 599)))) (.node 588 (.node 586 (.node 585 (.leaf 595) (.leaf 594)) (.node 587 (.leaf 596) (.leaf 597))) (.node 590 (.node 589 (.leaf 581) (.leaf 580)) (.node 591 (.leaf 579) (.leaf 578)))))

private def enumToLexChunk37 : LookupTree Nat :=
  (.node 600 (.node 596 (.node 594 (.node 593 (.leaf 576) (.leaf 577)) (.node 595 (.leaf 586) (.leaf 587))) (.node 598 (.node 597 (.leaf 583) (.leaf 582)) (.node 599 (.leaf 584) (.leaf 585)))) (.node 604 (.node 602 (.node 601 (.leaf 633) (.leaf 632)) (.node 603 (.leaf 635) (.leaf 634))) (.node 606 (.node 605 (.leaf 631) (.leaf 630)) (.node 607 (.leaf 639) (.leaf 638)))))

private def enumToLexChunk38 : LookupTree Nat :=
  (.node 616 (.node 612 (.node 610 (.node 609 (.leaf 641) (.leaf 640)) (.node 611 (.leaf 637) (.leaf 636))) (.node 614 (.node 613 (.leaf 647) (.leaf 646)) (.node 615 (.leaf 645) (.leaf 644)))) (.node 620 (.node 618 (.node 617 (.leaf 642) (.leaf 643)) (.node 619 (.leaf 627) (.leaf 626))) (.node 622 (.node 621 (.leaf 629) (.leaf 628)) (.node 623 (.leaf 625) (.leaf 624)))))

private def enumToLexChunk39 : LookupTree Nat :=
  (.node 632 (.node 628 (.node 626 (.node 625 (.leaf 657) (.leaf 656)) (.node 627 (.leaf 659) (.leaf 658))) (.node 630 (.node 629 (.leaf 655) (.leaf 654)) (.node 631 (.leaf 663) (.leaf 662)))) (.node 636 (.node 634 (.node 633 (.leaf 665) (.leaf 664)) (.node 635 (.leaf 661) (.leaf 660))) (.node 638 (.node 637 (.leaf 671) (.leaf 670)) (.node 639 (.leaf 669) (.leaf 668)))))

private def enumToLexChunk40 : LookupTree Nat :=
  (.node 648 (.node 644 (.node 642 (.node 641 (.leaf 666) (.leaf 667)) (.node 643 (.leaf 651) (.leaf 650))) (.node 646 (.node 645 (.leaf 653) (.leaf 652)) (.node 647 (.leaf 649) (.leaf 648)))) (.node 652 (.node 650 (.node 649 (.leaf 687) (.leaf 686)) (.node 651 (.leaf 689) (.leaf 688))) (.node 654 (.node 653 (.leaf 685) (.leaf 684)) (.node 655 (.leaf 681) (.leaf 680)))))

private def enumToLexChunk41 : LookupTree Nat :=
  (.node 664 (.node 660 (.node 658 (.node 657 (.leaf 683) (.leaf 682)) (.node 659 (.leaf 679) (.leaf 678))) (.node 662 (.node 661 (.leaf 693) (.leaf 692)) (.node 663 (.leaf 695) (.leaf 694)))) (.node 668 (.node 666 (.node 665 (.leaf 691) (.leaf 690)) (.node 667 (.leaf 673) (.leaf 672))) (.node 670 (.node 669 (.leaf 676) (.leaf 677)) (.node 671 (.leaf 675) (.leaf 674)))))

private def enumToLexChunk42 : LookupTree Nat :=
  (.node 680 (.node 676 (.node 674 (.node 673 (.leaf 713) (.leaf 712)) (.node 675 (.leaf 711) (.leaf 710))) (.node 678 (.node 677 (.leaf 708) (.leaf 709)) (.node 679 (.leaf 719) (.leaf 718)))) (.node 684 (.node 682 (.node 681 (.leaf 717) (.leaf 716)) (.node 683 (.leaf 714) (.leaf 715))) (.node 686 (.node 685 (.leaf 707) (.leaf 706)) (.node 687 (.leaf 705) (.leaf 704)))))

private def enumToLexChunk43 : LookupTree Nat :=
  (.node 696 (.node 692 (.node 690 (.node 689 (.leaf 702) (.leaf 703)) (.node 691 (.leaf 700) (.leaf 701))) (.node 694 (.node 693 (.leaf 697) (.leaf 696)) (.node 695 (.leaf 698) (.leaf 699)))) (.node 700 (.node 698 (.node 697 (.leaf 609) (.leaf 608)) (.node 699 (.leaf 611) (.leaf 610))) (.node 702 (.node 701 (.leaf 607) (.leaf 606)) (.node 703 (.leaf 615) (.leaf 614)))))

private def enumToLexChunk44 : LookupTree Nat :=
  (.node 712 (.node 708 (.node 706 (.node 705 (.leaf 617) (.leaf 616)) (.node 707 (.leaf 613) (.leaf 612))) (.node 710 (.node 709 (.leaf 623) (.leaf 622)) (.node 711 (.leaf 621) (.leaf 620)))) (.node 716 (.node 714 (.node 713 (.leaf 618) (.leaf 619)) (.node 715 (.leaf 603) (.leaf 602))) (.node 718 (.node 717 (.leaf 605) (.leaf 604)) (.node 719 (.leaf 601) (.leaf 600)))))

private def enumToLexData : LookupTree Nat :=
  (.node 352 (.node 176 (.node 80 (.node 32 (.node 16 enumToLexChunk0 enumToLexChunk1) (.node 48 enumToLexChunk2 (.node 64 enumToLexChunk3 enumToLexChunk4))) (.node 128 (.node 96 enumToLexChunk5 (.node 112 enumToLexChunk6 enumToLexChunk7)) (.node 144 enumToLexChunk8 (.node 160 enumToLexChunk9 enumToLexChunk10)))) (.node 256 (.node 208 (.node 192 enumToLexChunk11 enumToLexChunk12) (.node 224 enumToLexChunk13 (.node 240 enumToLexChunk14 enumToLexChunk15))) (.node 304 (.node 272 enumToLexChunk16 (.node 288 enumToLexChunk17 enumToLexChunk18)) (.node 320 enumToLexChunk19 (.node 336 enumToLexChunk20 enumToLexChunk21))))) (.node 528 (.node 432 (.node 384 (.node 368 enumToLexChunk22 enumToLexChunk23) (.node 400 enumToLexChunk24 (.node 416 enumToLexChunk25 enumToLexChunk26))) (.node 480 (.node 448 enumToLexChunk27 (.node 464 enumToLexChunk28 enumToLexChunk29)) (.node 496 enumToLexChunk30 (.node 512 enumToLexChunk31 enumToLexChunk32)))) (.node 624 (.node 576 (.node 544 enumToLexChunk33 (.node 560 enumToLexChunk34 enumToLexChunk35)) (.node 592 enumToLexChunk36 (.node 608 enumToLexChunk37 enumToLexChunk38))) (.node 672 (.node 640 enumToLexChunk39 (.node 656 enumToLexChunk40 enumToLexChunk41)) (.node 688 enumToLexChunk42 (.node 704 enumToLexChunk43 enumToLexChunk44))))))

def enumToLex (p : Fin 720) : Fin 720 :=
  ⟨enumToLexData.get p.val % 720, Nat.mod_lt _ (by decide)⟩

end SingleSpectrum.C5Certificate
