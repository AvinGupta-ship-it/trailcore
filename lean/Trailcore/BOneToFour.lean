import Trailcore.Cores

/-!
# The matroids `B1`, …, `B4`

Computation 12.1: excluded minors for strong base reorderability without universally invalid pairing whose valid
splits contain no trail core. Whether they have the Kőnig property is open.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The bases of `B1`. -/
def basesB1 : List ℕ :=
  [31, 59, 61, 79, 87, 91, 93, 94, 107, 109, 115, 117, 121, 122, 124, 143, 151, 155, 158, 171, 173, 179, 181, 185,
   186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 234, 236, 241, 242, 244, 248, 271, 279, 283,
   285, 286, 299, 301, 307, 309, 313, 314, 316, 327, 331, 334, 341, 345, 348, 355, 357, 361, 362, 364, 369, 376, 395,
   397, 398, 403, 405, 406, 409, 410, 412, 425, 426, 428, 433, 434, 436, 451, 453, 454, 457, 458, 460, 465, 468, 472,
   481, 482, 484, 488, 496, 527, 535, 539, 541, 542, 555, 557, 563, 565, 570, 572, 583, 587, 589, 590, 597, 601, 604,
   611, 613, 617, 618, 620, 625, 632, 651, 653, 654, 659, 661, 662, 665, 666, 668, 681, 682, 684, 689, 690, 692, 696,
   707, 709, 710, 713, 714, 721, 724, 728, 737, 738, 740, 744, 752, 781, 789, 793, 796, 809, 817, 824, 837, 841, 844,
   865, 872, 905, 908, 913, 916, 920, 936, 944, 961, 964, 968, 992]

theorem basesB1_ok : listOk 10 basesB1 = true := by decide +kernel

/-- The matroid `B1`. -/
noncomputable def B1 : Matroid (Fin 10) := listMatroid 10 basesB1 basesB1_ok

/-- `B1` is an excluded minor for strong base reorderability. -/
theorem B1_excluded : IsExcludedMinorSBRO B1 :=
  excluded_sbro_of_ok (r := 5) basesB1_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB1_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B1` has a transversal that is a valid split. -/
theorem B1_no_invalid : hitOk (fun t => sel (bit (union basesB1) t) (bit (union basesB1) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB1 "data/nocoreB1.txt"

/-- The bases of `B1` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B1_no_core : CoreFree B1 := no_core_of_refuted basesB1_ok
  (CoreModel.not_model (gs := NoCoreB1.gens) NoCoreB1.refuted (by decide +kernel) (by decide +kernel))

/-- The bases of `B2`. -/
def basesB2 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158,
   171, 173, 179, 181, 185, 186, 188, 199, 203, 205, 206, 213, 214, 217, 218, 220, 227, 229, 233, 234, 236, 241, 242,
   244, 248, 271, 279, 283, 285, 286, 299, 302, 307, 310, 313, 314, 316, 327, 331, 333, 334, 341, 345, 348, 355, 358,
   361, 362, 364, 369, 372, 376, 397, 398, 405, 406, 409, 410, 412, 425, 426, 428, 433, 434, 436, 453, 454, 457, 458,
   460, 468, 472, 481, 482, 484, 488, 496, 527, 535, 539, 541, 542, 555, 557, 558, 563, 565, 566, 570, 572, 583, 587,
   589, 590, 597, 601, 604, 611, 613, 614, 617, 618, 620, 625, 628, 632, 653, 654, 661, 662, 665, 666, 668, 681, 682,
   684, 689, 690, 692, 696, 709, 710, 713, 714, 724, 728, 737, 738, 740, 744, 752, 781, 789, 793, 796, 809, 812, 817,
   820, 824, 837, 841, 844, 865, 868, 872, 908, 916, 920, 936, 944, 964, 968, 992]

theorem basesB2_ok : listOk 10 basesB2 = true := by decide +kernel

/-- The matroid `B2`. -/
noncomputable def B2 : Matroid (Fin 10) := listMatroid 10 basesB2 basesB2_ok

/-- `B2` is an excluded minor for strong base reorderability. -/
theorem B2_excluded : IsExcludedMinorSBRO B2 :=
  excluded_sbro_of_ok (r := 5) basesB2_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB2_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B2` has a transversal that is a valid split. -/
theorem B2_no_invalid : hitOk (fun t => sel (bit (union basesB2) t) (bit (union basesB2) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB2 "data/nocoreB2.txt"

/-- The bases of `B2` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B2_no_core : CoreFree B2 := no_core_of_refuted basesB2_ok
  (CoreModel.not_model (gs := NoCoreB2.gens) NoCoreB2.refuted (by decide +kernel) (by decide +kernel))

/-- The bases of `B3`. -/
def basesB3 : List ℕ :=
  [31, 47, 55, 59, 62, 87, 91, 93, 103, 107, 109, 115, 117, 118, 121, 122, 124, 143, 151, 167, 171, 174, 179, 182,
   199, 203, 205, 211, 213, 227, 229, 230, 233, 234, 236, 241, 242, 244, 271, 279, 283, 285, 286, 295, 299, 301, 302,
   307, 309, 313, 314, 316, 327, 331, 333, 341, 342, 345, 346, 348, 355, 357, 358, 361, 362, 364, 369, 370, 372, 391,
   395, 397, 398, 403, 405, 406, 419, 421, 422, 425, 426, 428, 433, 434, 436, 451, 453, 454, 457, 458, 460, 465, 466,
   468, 481, 482, 484, 527, 541, 551, 555, 557, 558, 565, 569, 572, 583, 587, 589, 597, 601, 611, 613, 614, 617, 618,
   620, 625, 628, 632, 647, 653, 661, 675, 677, 678, 681, 684, 689, 692, 707, 709, 713, 721, 738, 740, 744, 752, 775,
   779, 781, 782, 789, 793, 796, 803, 805, 809, 810, 812, 817, 824, 837, 838, 841, 842, 844, 852, 856, 865, 866, 868,
   872, 880, 899, 902, 905, 908, 913, 916, 929, 930, 932, 936, 944, 961, 962, 964, 968, 976, 992]

theorem basesB3_ok : listOk 10 basesB3 = true := by decide +kernel

/-- The matroid `B3`. -/
noncomputable def B3 : Matroid (Fin 10) := listMatroid 10 basesB3 basesB3_ok

/-- `B3` is an excluded minor for strong base reorderability. -/
theorem B3_excluded : IsExcludedMinorSBRO B3 :=
  excluded_sbro_of_ok (r := 5) basesB3_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB3_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B3` has a transversal that is a valid split. -/
theorem B3_no_invalid : hitOk (fun t => sel (bit (union basesB3) t) (bit (union basesB3) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB3 "data/nocoreB3.txt"

/-- The bases of `B3` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B3_no_core : CoreFree B3 := no_core_of_refuted basesB3_ok
  (CoreModel.not_model (gs := NoCoreB3.gens) NoCoreB3.refuted (by decide +kernel) (by decide +kernel))

/-- The bases of `B4`. -/
def basesB4 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 109, 117, 121, 124, 143, 151, 157, 158, 167, 171, 173, 174, 179, 182,
   185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 229, 233, 236, 241, 244, 248, 271, 283, 285, 295,
   299, 302, 307, 309, 313, 314, 316, 327, 331, 333, 334, 339, 341, 345, 346, 348, 357, 361, 364, 369, 376, 391, 395,
   397, 398, 403, 405, 409, 410, 412, 419, 421, 422, 425, 428, 433, 434, 436, 440, 451, 453, 454, 465, 466, 468, 481,
   484, 496, 535, 539, 551, 555, 563, 565, 566, 569, 570, 583, 587, 595, 597, 598, 601, 602, 613, 617, 625, 628, 632,
   647, 651, 659, 661, 662, 665, 666, 675, 677, 678, 681, 682, 689, 690, 692, 696, 707, 709, 710, 713, 714, 722, 724,
   728, 737, 740, 744, 752, 775, 779, 787, 789, 793, 806, 810, 818, 820, 824, 837, 838, 841, 842, 849, 850, 852, 856,
   868, 872, 880, 899, 901, 902, 905, 906, 913, 914, 916, 920, 930, 932, 936, 944, 961, 962, 976, 992]

theorem basesB4_ok : listOk 10 basesB4 = true := by decide +kernel

/-- The matroid `B4`. -/
noncomputable def B4 : Matroid (Fin 10) := listMatroid 10 basesB4 basesB4_ok

/-- `B4` is an excluded minor for strong base reorderability. -/
theorem B4_excluded : IsExcludedMinorSBRO B4 :=
  excluded_sbro_of_ok (r := 5) basesB4_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB4_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B4` has a transversal that is a valid split. -/
theorem B4_no_invalid : hitOk (fun t => sel (bit (union basesB4) t) (bit (union basesB4) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB4 "data/nocoreB4.txt"

/-- The bases of `B4` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B4_no_core : CoreFree B4 := no_core_of_refuted basesB4_ok
  (CoreModel.not_model (gs := NoCoreB4.gens) NoCoreB4.refuted (by decide +kernel) (by decide +kernel))

end Trailcore
