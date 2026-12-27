import Trailcore.Cores

/-!
# The statements about universally invalid pairings in rank five

The matroids `F₁, …, F₄` as patterns, and the data of the two finite statements used for Computation 12.2.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The sets with five elements that are not bases of `F1`. -/
def nonbasesF1 : List ℕ :=
  [47, 59, 62, 87, 91, 94, 107, 110, 115, 118, 121, 122, 124, 171, 174, 186, 205, 211, 214, 218, 234, 242, 248, 271,
   279, 283, 295, 299, 301, 302, 307, 313, 314, 327, 331, 339, 341, 342, 345, 346, 355, 361, 362, 369, 370, 376,
   391, 395, 403, 419, 425, 426, 451, 465, 466, 527, 535, 542, 551, 555, 557, 558, 566, 570, 572, 583, 590, 595,
   597, 598, 602, 604, 614, 618, 620, 626, 628, 632, 647, 654, 662, 678, 682, 684, 710, 722, 724, 775, 779, 781,
   782, 787, 789, 790, 803, 805, 806, 809, 810, 812, 835, 837, 838, 849, 850, 852, 899, 901, 902, 944]

/-- `F1` as a pattern. -/
def patF1 : Pattern := ⟨10, basesF1, nonbasesF1⟩

instance : NeZero patF1.size := inferInstanceAs (NeZero 10)

theorem F1_describes : Describes patF1 F1 (lab 10) univ 5 := describes_list (P := patF1) basesF1_ok (by decide +kernel)

/-- The sets with five elements that are not bases of `F2`. -/
def nonbasesF2 : List ℕ :=
  [55, 62, 93, 118, 151, 155, 157, 167, 179, 181, 182, 185, 205, 211, 213, 217, 220, 241, 285, 310, 333, 339, 341,
   342, 345, 346, 348, 358, 369, 370, 372, 376, 397, 398, 403, 405, 409, 412, 428, 433, 451, 453, 457, 460, 465,
   466, 468, 472, 481, 496, 566, 595, 598, 602, 614, 617, 626, 628, 654, 659, 661, 665, 689, 707, 721, 722, 775,
   779, 782, 787, 790, 794, 803, 806, 810, 818, 820, 835, 838, 842, 849, 850, 852, 856, 866, 868, 880, 899, 902,
   906, 908, 913, 914, 930, 961, 962, 976]

/-- `F2` as a pattern. -/
def patF2 : Pattern := ⟨10, basesF2, nonbasesF2⟩

instance : NeZero patF2.size := inferInstanceAs (NeZero 10)

theorem F2_describes : Describes patF2 F2 (lab 10) univ 5 := describes_list (P := patF2) basesF2_ok (by decide +kernel)

/-- The sets with five elements that are not bases of `F3`. -/
def nonbasesF3 : List ℕ :=
  [61, 93, 103, 107, 109, 115, 117, 121, 124, 155, 158, 167, 186, 199, 218, 227, 229, 230, 233, 241, 271, 279, 285,
   295, 301, 309, 313, 314, 316, 327, 333, 341, 345, 348, 355, 357, 358, 361, 364, 369, 372, 376, 391, 397, 405,
   410, 419, 421, 422, 426, 434, 440, 451, 453, 454, 481, 482, 484, 535, 539, 563, 595, 611, 613, 617, 625, 626,
   651, 659, 665, 666, 716, 737, 775, 781, 787, 789, 790, 805, 824, 837, 865, 868, 901, 930]

/-- `F3` as a pattern. -/
def patF3 : Pattern := ⟨10, basesF3, nonbasesF3⟩

instance : NeZero patF3.size := inferInstanceAs (NeZero 10)

theorem F3_describes : Describes patF3 F3 (lab 10) univ 5 := describes_list (P := patF3) basesF3_ok (by decide +kernel)

/-- The sets with five elements that are not bases of `F4`. -/
def nonbasesF4 : List ℕ :=
  [61, 143, 155, 157, 171, 173, 181, 185, 188, 203, 205, 217, 230, 233, 283, 286, 314, 333, 346, 369, 395, 397, 403,
   409, 410, 425, 453, 457, 460, 527, 541, 542, 557, 558, 563, 565, 569, 572, 589, 590, 604, 620, 625, 647, 651,
   653, 654, 661, 665, 668, 677, 681, 684, 689, 692, 696, 709, 713, 716, 781, 782, 790, 794, 796, 812, 817, 835,
   837, 841, 844, 849, 865, 880, 901, 905, 908, 961, 964, 968]

/-- `F4` as a pattern. -/
def patF4 : Pattern := ⟨10, basesF4, nonbasesF4⟩

instance : NeZero patF4.size := inferInstanceAs (NeZero 10)

theorem F4_describes : Describes patF4 F4 (lab 10) univ 5 := describes_list (P := patF4) basesF4_ok (by decide +kernel)

/-- The transversals of the pairs `{0, 1}, …, {8, 9}`. -/
def crossing : List ℕ := [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].flatMap fun c => [0, 1].flatMap fun d =>
  [0, 1].map fun e => (1 <<< a) + (4 <<< b) + (16 <<< c) + (64 <<< d) + (256 <<< e)

/-- The order of the sets for symmetry breaking. -/
def ordF : List ℕ :=
  [341, 342, 345, 346, 357, 358, 361, 362, 405, 406, 409, 410, 421, 422, 425, 426, 597, 598, 601, 602, 613, 614,
   617, 618, 661, 662, 665, 666, 677, 678, 681, 682, 87, 91, 93, 94, 103, 107, 109, 110, 117, 118, 121, 122, 151,
   155, 157, 158, 167, 171, 173, 174, 181, 182, 185, 186, 213, 214, 217, 218, 229, 230, 233, 234, 279, 283, 285,
   286, 295, 299, 301, 302, 309, 310, 313, 314, 327, 331, 333, 334, 339, 348, 355, 364, 369, 370, 372, 376, 391,
   395, 397, 398, 403, 412, 419, 428, 433, 434, 436, 440, 453, 454, 457, 458, 465, 466, 468, 472, 481, 482, 484,
   488, 535, 539, 541, 542, 551, 555, 557, 558, 565, 566, 569, 570, 583, 587, 589, 590, 595, 604, 611, 620, 625,
   626, 628, 632, 647, 651, 653, 654, 659, 668, 675, 684, 689, 690, 692, 696, 709, 710, 713, 714, 721, 722, 724,
   728, 737, 738, 740, 744, 789, 790, 793, 794, 805, 806, 809, 810, 837, 838, 841, 842, 849, 850, 852, 856, 865,
   866, 868, 872, 901, 902, 905, 906, 913, 914, 916, 920, 929, 930, 932, 936, 31, 47, 55, 59, 61, 62, 79, 115, 124,
   143, 179, 188, 199, 203, 205, 206, 211, 220, 227, 236, 241, 242, 244, 248, 271, 307, 316, 451, 460, 496, 527,
   563, 572, 707, 716, 752, 775, 779, 781, 782, 787, 796, 803, 812, 817, 818, 820, 824, 835, 844, 880, 899, 908,
   944, 961, 962, 964, 968, 976, 992]

/-- The data of the statements; `X` is a valid split that is not a transversal. -/
def failRules (X : ℕ) : Rules := ⟨10, [X, 1023 ^^^ X], [patK4, patJ, patF1, patF2, patF3, patF4],
  false, ordF, crossing, false⟩

end Trailcore
