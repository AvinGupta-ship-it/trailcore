import Trailcore.Cores

/-!
# The matroids `B5`, …, `B9`

Computation 12.1: excluded minors for strong base reorderability without universally invalid pairing whose valid
splits contain no trail core. Whether they have the Kőnig property is open.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The bases of `B5`. -/
def basesB5 : List ℕ :=
  [31, 47, 55, 59, 61, 87, 91, 93, 94, 103, 107, 109, 110, 117, 118, 121, 122, 124, 143, 155, 157, 167, 171, 173, 179,
   181, 185, 199, 203, 205, 206, 211, 213, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248, 271, 283, 285,
   286, 295, 299, 301, 302, 307, 309, 310, 313, 314, 316, 327, 331, 333, 334, 339, 341, 342, 345, 346, 348, 355, 357,
   358, 362, 364, 369, 370, 376, 395, 397, 398, 409, 410, 412, 419, 421, 422, 425, 426, 428, 433, 434, 436, 440, 451,
   453, 454, 457, 458, 465, 466, 468, 472, 481, 482, 484, 488, 496, 527, 539, 551, 555, 557, 563, 569, 583, 587, 589,
   590, 595, 601, 602, 611, 613, 614, 617, 618, 620, 625, 626, 632, 651, 653, 665, 675, 677, 681, 689, 707, 709, 713,
   714, 716, 721, 728, 738, 740, 744, 752, 779, 781, 782, 793, 794, 803, 805, 806, 809, 810, 812, 817, 818, 824, 835,
   837, 838, 841, 844, 849, 850, 856, 865, 866, 872, 905, 906, 908, 920, 929, 930, 932, 936, 944, 961, 962, 964, 968,
   976, 992]

theorem basesB5_ok : listOk 10 basesB5 = true := by decide +kernel

/-- The matroid `B5`. -/
noncomputable def B5 : Matroid (Fin 10) := listMatroid 10 basesB5 basesB5_ok

/-- `B5` is an excluded minor for strong base reorderability. -/
theorem B5_excluded : IsExcludedMinorSBRO B5 :=
  excluded_sbro_of_ok (r := 5) basesB5_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB5_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B5` has a transversal that is a valid split. -/
theorem B5_no_invalid : hitOk (fun t => sel (bit (union basesB5) t) (bit (union basesB5) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB5 "data/nocoreB5.txt"

/-- The bases of `B5` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B5_no_core : CoreFree B5 := no_core_of_refuted basesB5_ok
  (CoreModel.not_model (gs := NoCoreB5.gens) NoCoreB5.refuted (by decide +kernel) (by decide +kernel))

private theorem B5o0 : orderablePart 10 basesB5 ((basesB5.drop (24 * 0)).take 24) = true := by decide +kernel
private theorem B5o1 : orderablePart 10 basesB5 ((basesB5.drop (24 * 1)).take 24) = true := by decide +kernel
private theorem B5o2 : orderablePart 10 basesB5 ((basesB5.drop (24 * 2)).take 24) = true := by decide +kernel
private theorem B5o3 : orderablePart 10 basesB5 ((basesB5.drop (24 * 3)).take 24) = true := by decide +kernel
private theorem B5o4 : orderablePart 10 basesB5 ((basesB5.drop (24 * 4)).take 24) = true := by decide +kernel
private theorem B5o5 : orderablePart 10 basesB5 ((basesB5.drop (24 * 5)).take 24) = true := by decide +kernel
private theorem B5o6 : orderablePart 10 basesB5 ((basesB5.drop (24 * 6)).take 24) = true := by decide +kernel
private theorem B5o7 : orderablePart 10 basesB5 ((basesB5.drop (24 * 7)).take 24) = true := by decide +kernel

/-- `B5` is base-orderable. -/
theorem B5_baseOrderable : BaseOrderable B5 :=
  baseOrderable_of_ok basesB5_ok (orderableOk_of_parts (n := 8) (fun i hi => by
    interval_cases i
    exacts [B5o0, B5o1, B5o2, B5o3, B5o4, B5o5, B5o6, B5o7]) (by decide +kernel))

/-- The bases of `B6`. -/
def basesB6 : List ℕ :=
  [31, 47, 59, 61, 62, 87, 91, 94, 103, 107, 110, 115, 117, 118, 121, 124, 143, 151, 155, 157, 158, 167, 171, 173,
   174, 179, 181, 182, 186, 188, 199, 203, 206, 211, 213, 214, 217, 218, 220, 227, 229, 233, 234, 236, 241, 242, 244,
   248, 271, 279, 283, 285, 286, 295, 299, 307, 309, 310, 313, 314, 327, 331, 334, 339, 341, 342, 345, 346, 348, 355,
   358, 362, 369, 370, 372, 376, 391, 395, 397, 398, 403, 406, 409, 410, 412, 419, 421, 422, 425, 426, 433, 434, 436,
   440, 451, 453, 454, 457, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496, 535, 539, 551, 555, 563, 565, 566, 569,
   570, 595, 598, 602, 611, 614, 618, 625, 626, 628, 632, 647, 651, 659, 661, 662, 665, 666, 675, 677, 678, 681, 682,
   689, 690, 692, 696, 707, 710, 714, 721, 722, 724, 728, 737, 738, 740, 744, 752, 775, 779, 787, 789, 790, 793, 794,
   803, 817, 818, 835, 838, 842, 849, 852, 856, 866, 880, 901, 902, 905, 906, 913, 914, 916, 920, 929, 930, 944, 961,
   962, 964, 968, 976, 992]

theorem basesB6_ok : listOk 10 basesB6 = true := by decide +kernel

/-- The matroid `B6`. -/
noncomputable def B6 : Matroid (Fin 10) := listMatroid 10 basesB6 basesB6_ok

/-- `B6` is an excluded minor for strong base reorderability. -/
theorem B6_excluded : IsExcludedMinorSBRO B6 :=
  excluded_sbro_of_ok (r := 5) basesB6_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB6_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B6` has a transversal that is a valid split. -/
theorem B6_no_invalid : hitOk (fun t => sel (bit (union basesB6) t) (bit (union basesB6) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB6 "data/nocoreB6.txt"

/-- The bases of `B6` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B6_no_core : CoreFree B6 := no_core_of_refuted basesB6_ok
  (CoreModel.not_model (gs := NoCoreB6.gens) NoCoreB6.refuted (by decide +kernel) (by decide +kernel))

private theorem B6o0 : orderablePart 10 basesB6 ((basesB6.drop (24 * 0)).take 24) = true := by decide +kernel
private theorem B6o1 : orderablePart 10 basesB6 ((basesB6.drop (24 * 1)).take 24) = true := by decide +kernel
private theorem B6o2 : orderablePart 10 basesB6 ((basesB6.drop (24 * 2)).take 24) = true := by decide +kernel
private theorem B6o3 : orderablePart 10 basesB6 ((basesB6.drop (24 * 3)).take 24) = true := by decide +kernel
private theorem B6o4 : orderablePart 10 basesB6 ((basesB6.drop (24 * 4)).take 24) = true := by decide +kernel
private theorem B6o5 : orderablePart 10 basesB6 ((basesB6.drop (24 * 5)).take 24) = true := by decide +kernel
private theorem B6o6 : orderablePart 10 basesB6 ((basesB6.drop (24 * 6)).take 24) = true := by decide +kernel
private theorem B6o7 : orderablePart 10 basesB6 ((basesB6.drop (24 * 7)).take 24) = true := by decide +kernel

/-- `B6` is base-orderable. -/
theorem B6_baseOrderable : BaseOrderable B6 :=
  baseOrderable_of_ok basesB6_ok (orderableOk_of_parts (n := 8) (fun i hi => by
    interval_cases i
    exacts [B6o0, B6o1, B6o2, B6o3, B6o4, B6o5, B6o6, B6o7]) (by decide +kernel))

/-- The bases of `B7`. -/
def basesB7 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 91, 93, 94, 103, 109, 115, 117, 118, 121, 124, 143, 151, 155, 157, 158, 167, 171, 173,
   174, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 218, 220, 227, 229, 230, 233, 236, 241, 242, 244,
   248, 279, 285, 286, 295, 301, 302, 307, 309, 310, 313, 314, 327, 333, 334, 339, 341, 342, 345, 346, 348, 357, 358,
   364, 369, 370, 372, 376, 391, 397, 398, 403, 405, 406, 409, 410, 412, 419, 421, 425, 426, 428, 433, 434, 436, 440,
   451, 453, 454, 457, 458, 465, 466, 468, 472, 481, 482, 484, 488, 496, 535, 541, 551, 557, 563, 565, 566, 569, 572,
   583, 589, 595, 597, 598, 601, 604, 613, 625, 628, 647, 653, 659, 661, 662, 665, 668, 675, 678, 681, 684, 689, 690,
   692, 696, 707, 709, 710, 713, 716, 721, 722, 724, 728, 737, 740, 752, 789, 790, 796, 805, 806, 812, 817, 818, 820,
   824, 837, 838, 844, 849, 850, 852, 856, 868, 880, 901, 902, 908, 913, 914, 916, 920, 929, 930, 932, 936, 944, 961,
   962, 964, 968, 992]

theorem basesB7_ok : listOk 10 basesB7 = true := by decide +kernel

/-- The matroid `B7`. -/
noncomputable def B7 : Matroid (Fin 10) := listMatroid 10 basesB7 basesB7_ok

/-- `B7` is an excluded minor for strong base reorderability. -/
theorem B7_excluded : IsExcludedMinorSBRO B7 :=
  excluded_sbro_of_ok (r := 5) basesB7_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB7_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B7` has a transversal that is a valid split. -/
theorem B7_no_invalid : hitOk (fun t => sel (bit (union basesB7) t) (bit (union basesB7) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB7 "data/nocoreB7.txt"

/-- The bases of `B7` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B7_no_core : CoreFree B7 := no_core_of_refuted basesB7_ok
  (CoreModel.not_model (gs := NoCoreB7.gens) NoCoreB7.refuted (by decide +kernel) (by decide +kernel))

private theorem B7o0 : orderablePart 10 basesB7 ((basesB7.drop (24 * 0)).take 24) = true := by decide +kernel
private theorem B7o1 : orderablePart 10 basesB7 ((basesB7.drop (24 * 1)).take 24) = true := by decide +kernel
private theorem B7o2 : orderablePart 10 basesB7 ((basesB7.drop (24 * 2)).take 24) = true := by decide +kernel
private theorem B7o3 : orderablePart 10 basesB7 ((basesB7.drop (24 * 3)).take 24) = true := by decide +kernel
private theorem B7o4 : orderablePart 10 basesB7 ((basesB7.drop (24 * 4)).take 24) = true := by decide +kernel
private theorem B7o5 : orderablePart 10 basesB7 ((basesB7.drop (24 * 5)).take 24) = true := by decide +kernel
private theorem B7o6 : orderablePart 10 basesB7 ((basesB7.drop (24 * 6)).take 24) = true := by decide +kernel
private theorem B7o7 : orderablePart 10 basesB7 ((basesB7.drop (24 * 7)).take 24) = true := by decide +kernel

/-- `B7` is base-orderable. -/
theorem B7_baseOrderable : BaseOrderable B7 :=
  baseOrderable_of_ok basesB7_ok (orderableOk_of_parts (n := 8) (fun i hi => by
    interval_cases i
    exacts [B7o0, B7o1, B7o2, B7o3, B7o4, B7o5, B7o6, B7o7]) (by decide +kernel))

/-- The bases of `B8`. -/
def basesB8 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 91, 93, 94, 103, 109, 115, 117, 118, 121, 124, 143, 151, 155, 157, 158, 167, 171, 173,
   174, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 218, 220, 227, 229, 230, 233, 236, 241, 242, 244,
   248, 279, 285, 286, 295, 301, 302, 307, 309, 310, 313, 314, 316, 327, 333, 334, 339, 341, 342, 345, 346, 357, 358,
   364, 369, 370, 372, 376, 391, 397, 398, 403, 405, 406, 409, 410, 412, 419, 421, 425, 426, 428, 433, 434, 436, 440,
   451, 453, 454, 457, 458, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496, 535, 541, 551, 557, 563, 565, 566, 569,
   572, 583, 589, 595, 597, 598, 601, 604, 613, 625, 628, 647, 653, 659, 661, 662, 665, 668, 675, 678, 681, 684, 689,
   690, 692, 696, 707, 709, 710, 713, 716, 721, 722, 724, 728, 737, 740, 752, 789, 790, 796, 805, 806, 812, 817, 818,
   824, 837, 838, 844, 849, 850, 852, 856, 868, 880, 901, 902, 908, 913, 914, 916, 920, 929, 930, 932, 936, 944, 961,
   962, 964, 968, 992]

theorem basesB8_ok : listOk 10 basesB8 = true := by decide +kernel

/-- The matroid `B8`. -/
noncomputable def B8 : Matroid (Fin 10) := listMatroid 10 basesB8 basesB8_ok

/-- `B8` is an excluded minor for strong base reorderability. -/
theorem B8_excluded : IsExcludedMinorSBRO B8 :=
  excluded_sbro_of_ok (r := 5) basesB8_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB8_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B8` has a transversal that is a valid split. -/
theorem B8_no_invalid : hitOk (fun t => sel (bit (union basesB8) t) (bit (union basesB8) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB8 "data/nocoreB8.txt"

/-- The bases of `B8` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B8_no_core : CoreFree B8 := no_core_of_refuted basesB8_ok
  (CoreModel.not_model (gs := NoCoreB8.gens) NoCoreB8.refuted (by decide +kernel) (by decide +kernel))

private theorem B8o0 : orderablePart 10 basesB8 ((basesB8.drop (24 * 0)).take 24) = true := by decide +kernel
private theorem B8o1 : orderablePart 10 basesB8 ((basesB8.drop (24 * 1)).take 24) = true := by decide +kernel
private theorem B8o2 : orderablePart 10 basesB8 ((basesB8.drop (24 * 2)).take 24) = true := by decide +kernel
private theorem B8o3 : orderablePart 10 basesB8 ((basesB8.drop (24 * 3)).take 24) = true := by decide +kernel
private theorem B8o4 : orderablePart 10 basesB8 ((basesB8.drop (24 * 4)).take 24) = true := by decide +kernel
private theorem B8o5 : orderablePart 10 basesB8 ((basesB8.drop (24 * 5)).take 24) = true := by decide +kernel
private theorem B8o6 : orderablePart 10 basesB8 ((basesB8.drop (24 * 6)).take 24) = true := by decide +kernel
private theorem B8o7 : orderablePart 10 basesB8 ((basesB8.drop (24 * 7)).take 24) = true := by decide +kernel

/-- `B8` is base-orderable. -/
theorem B8_baseOrderable : BaseOrderable B8 :=
  baseOrderable_of_ok basesB8_ok (orderableOk_of_parts (n := 8) (fun i hi => by
    interval_cases i
    exacts [B8o0, B8o1, B8o2, B8o3, B8o4, B8o5, B8o6, B8o7]) (by decide +kernel))

/-- The bases of `B9`. -/
def basesB9 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 107, 109, 110, 115, 117, 118, 122, 124, 151, 155, 157, 158, 167, 171, 173,
   174, 181, 182, 185, 186, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242,
   244, 248, 283, 285, 286, 299, 301, 302, 307, 309, 310, 331, 333, 334, 339, 341, 342, 346, 348, 362, 364, 370, 372,
   403, 405, 406, 409, 410, 419, 421, 422, 425, 426, 433, 434, 451, 453, 454, 457, 458, 465, 466, 468, 472, 482, 484,
   488, 496, 527, 539, 541, 542, 551, 555, 558, 563, 565, 566, 569, 572, 583, 587, 589, 590, 595, 597, 598, 601, 602,
   604, 611, 613, 614, 617, 618, 620, 625, 626, 628, 632, 647, 651, 653, 654, 659, 661, 662, 665, 666, 668, 675, 677,
   678, 681, 682, 684, 689, 690, 692, 696, 707, 709, 710, 713, 714, 716, 721, 722, 724, 728, 737, 738, 740, 744, 752,
   779, 781, 782, 793, 796, 803, 805, 806, 809, 812, 817, 820, 835, 837, 838, 841, 842, 844, 849, 852, 856, 866, 868,
   872, 880, 899, 901, 902, 905, 906, 913, 916, 920, 929, 930, 932, 936, 944, 961, 962, 964, 968, 976, 992]

theorem basesB9_ok : listOk 10 basesB9 = true := by decide +kernel

/-- The matroid `B9`. -/
noncomputable def B9 : Matroid (Fin 10) := listMatroid 10 basesB9 basesB9_ok

/-- `B9` is an excluded minor for strong base reorderability. -/
theorem B9_excluded : IsExcludedMinorSBRO B9 :=
  excluded_sbro_of_ok (r := 5) basesB9_ok rfl (by decide +kernel) (by decide +kernel)
    (not_sbro_of_ok basesB9_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Every pairing of the ground set of `B9` has a transversal that is a valid split. -/
theorem B9_no_invalid : hitOk (fun t => sel (bit (union basesB9) t) (bit (union basesB9) (full 10 ^^^ t)) false) 6
    (List.range 10) [0] = true := by decide +kernel

load_refutation NoCoreB9 "data/nocoreB9.txt"

/-- The bases of `B9` contain no trail core on the ground set and dominate no identically self-dual matroid. -/
theorem B9_no_core : CoreFree B9 := no_core_of_refuted basesB9_ok
  (CoreModel.not_model (gs := NoCoreB9.gens) NoCoreB9.refuted (by decide +kernel) (by decide +kernel))

private theorem B9o0 : orderablePart 10 basesB9 ((basesB9.drop (24 * 0)).take 24) = true := by decide +kernel
private theorem B9o1 : orderablePart 10 basesB9 ((basesB9.drop (24 * 1)).take 24) = true := by decide +kernel
private theorem B9o2 : orderablePart 10 basesB9 ((basesB9.drop (24 * 2)).take 24) = true := by decide +kernel
private theorem B9o3 : orderablePart 10 basesB9 ((basesB9.drop (24 * 3)).take 24) = true := by decide +kernel
private theorem B9o4 : orderablePart 10 basesB9 ((basesB9.drop (24 * 4)).take 24) = true := by decide +kernel
private theorem B9o5 : orderablePart 10 basesB9 ((basesB9.drop (24 * 5)).take 24) = true := by decide +kernel
private theorem B9o6 : orderablePart 10 basesB9 ((basesB9.drop (24 * 6)).take 24) = true := by decide +kernel
private theorem B9o7 : orderablePart 10 basesB9 ((basesB9.drop (24 * 7)).take 24) = true := by decide +kernel
private theorem B9o8 : orderablePart 10 basesB9 ((basesB9.drop (24 * 8)).take 24) = true := by decide +kernel

/-- `B9` is base-orderable. -/
theorem B9_baseOrderable : BaseOrderable B9 :=
  baseOrderable_of_ok basesB9_ok (orderableOk_of_parts (n := 9) (fun i hi => by
    interval_cases i
    exacts [B9o0, B9o1, B9o2, B9o3, B9o4, B9o5, B9o6, B9o7, B9o8]) (by decide +kernel))

end Trailcore
