import Trailcore.Tests

/-!
# The matroid `X₁₀`

Theorem 7: `X₁₀` has the Kőnig property and is not strongly base reorderable. Its bases contain the bases of
an identically self-dual matroid.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The circuit-hyperplanes of `X₁₀`. The elements `0, …, 7` are the points of the affine cube, `8` and `9` the two
further elements: the faces of the cube with one of them and the other planes with the other one. -/
def hyperplanesX10 : List ℕ :=
  [271, 307, 341, 426, 460, 496, 572, 602, 614, 617, 662, 665, 677, 707]

/-- The bases of `X₁₀`: all other sets with five elements. -/
def basesX10 : List ℕ :=
  [31, 47, 79, 143, 527, 55, 87, 151, 279, 535, 103, 167, 295, 551, 199, 327, 583, 391, 647, 775, 59, 91, 155, 283,
   539, 107, 171, 299, 555, 203, 331, 587, 395, 651, 779, 115, 179, 563, 211, 339, 595, 403, 659, 787, 227, 355, 611,
   419, 675, 803, 451, 835, 899, 61, 93, 157, 285, 541, 109, 173, 301, 557, 205, 333, 589, 397, 653, 781, 117, 181,
   309, 565, 213, 597, 405, 661, 789, 229, 357, 613, 421, 805, 453, 709, 837, 901, 121, 185, 313, 569, 217, 345, 601,
   409, 793, 233, 361, 425, 681, 809, 457, 713, 841, 905, 241, 369, 625, 433, 689, 817, 465, 721, 849, 913, 481, 737,
   865, 929, 961, 62, 94, 158, 286, 542, 110, 174, 302, 558, 206, 334, 590, 398, 654, 782, 118, 182, 310, 566, 214,
   342, 598, 406, 790, 230, 358, 422, 678, 806, 454, 710, 838, 902, 122, 186, 314, 570, 218, 346, 410, 666, 794, 234,
   362, 618, 682, 810, 458, 714, 842, 906, 242, 370, 626, 434, 690, 818, 466, 722, 850, 914, 482, 738, 866, 930, 962,
   124, 188, 316, 220, 348, 604, 412, 668, 796, 236, 364, 620, 428, 684, 812, 716, 844, 908, 244, 372, 628, 436, 692,
   820, 468, 724, 852, 916, 484, 740, 868, 932, 964, 248, 376, 632, 440, 696, 824, 472, 728, 856, 920, 488, 744, 872,
   936, 968, 752, 880, 944, 976, 992]

/-- The bases of an identically self-dual matroid. -/
def coreX10 : List ℕ :=
  [31, 47, 55, 59, 79, 91, 94, 103, 110, 115, 118, 122, 143, 151, 158, 171, 174, 179, 182, 186, 199, 203, 211, 214,
   218, 227, 230, 234, 279, 283, 285, 286, 295, 299, 301, 302, 309, 310, 313, 314, 327, 331, 333, 334, 339, 342, 345,
   348, 355, 357, 362, 364, 369, 370, 372, 376, 391, 395, 397, 398, 403, 405, 410, 412, 419, 422, 425, 428, 433, 434,
   436, 440, 453, 454, 457, 458, 465, 466, 468, 472, 481, 482, 484, 488, 535, 539, 541, 542, 551, 555, 557, 558, 565,
   566, 569, 570, 583, 587, 589, 590, 595, 598, 601, 604, 611, 613, 618, 620, 625, 626, 628, 632, 647, 651, 653, 654,
   659, 661, 666, 668, 675, 678, 681, 684, 689, 690, 692, 696, 709, 710, 713, 714, 721, 722, 724, 728, 737, 738, 740,
   744, 789, 793, 796, 805, 809, 812, 820, 824, 837, 841, 844, 849, 852, 865, 872, 880, 901, 905, 908, 913, 920, 929,
   932, 944, 964, 968, 976, 992]

theorem basesX10_ok : listOk 10 basesX10 = true := by decide +kernel
theorem coreX10_ok : listOk 10 coreX10 = true := by decide +kernel

/-- The two lists contain every set with five elements exactly once. -/
theorem basesX10_eq : allB (fun X => sel ((pop 10 X).beq 5) (sel (bit (union basesX10) X) (!bit (union hyperplanesX10) X)
    (bit (union hyperplanesX10) X)) true) (List.range 1024) = true := by decide +kernel

/-- The matroid `X₁₀`. -/
noncomputable def X10 : Matroid (Fin 10) := listMatroid 10 basesX10 basesX10_ok

/-- The identically self-dual matroid. -/
noncomputable def X10core : Matroid (Fin 10) := listMatroid 10 coreX10 coreX10_ok

theorem X10core_selfDual (B : Set (Fin 10)) (hB : X10core.IsBase B) : X10core.IsBase (X10core.E \ B) := by
  obtain ⟨X, hX, rfl⟩ := hB
  have h1 : allB (fun X => bit (union coreX10) (full 10 ^^^ X)) coreX10 = true := by decide +kernel
  have h2 := allB_iff.1 h1 X hX
  rw [bit_eq, testBit_union] at h2
  refine ⟨_, h2, ?_⟩
  rw [mset_compl, coe_sdiff, coe_univ]; rfl

theorem X10core_le {B : Set (Fin 10)} (hB : X10core.IsBase B) : X10.IsBase B := by
  obtain ⟨X, hX, rfl⟩ := hB
  have h1 : allB (fun X => bit (union basesX10) X) coreX10 = true := by decide +kernel
  have h2 := allB_iff.1 h1 X hX
  rw [bit_eq, testBit_union] at h2
  exact ⟨X, h2, rfl⟩

theorem X10_reroutable : Reroutable X10 :=
  reroutable_of_full basesX10_ok (r := 5) rfl (by decide +kernel) (by decide +kernel)
    (isTrailCore_of_selfDual X10core univ (by rw [coe_univ]; rfl) X10core_selfDual).isRerouting
    fun _ hY => X10core_le hY

/-- **Theorem 7.** `X₁₀` has the Kőnig property and is not strongly base reorderable. -/
theorem X10_konig_not_sbro : Konig X10 ∧ ¬ SBRO X10 :=
  ⟨X10_reroutable.konig, not_sbro_of_ok basesX10_ok (A := 31) (n := 6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)⟩

/-- `X₁₀` is an excluded minor for the class of strongly base reorderable matroids. -/
theorem X10_excluded : IsExcludedMinorSBRO X10 := by
  have hr : allB (fun X => (pop 10 X).beq 5) basesX10 = true := by decide +kernel
  have hr' : ∀ X ∈ basesX10, pop 10 X = 5 := fun X hX => Nat.eq_of_beq_eq_true (allB_iff.1 hr X hX)
  refine ⟨X10_konig_not_sbro.2, fun N hN => sbro_of_proper (r := 5) (by simp) (fun B hB => ?_)
    (fun B B' hB hB' hne => proper_of_ok basesX10_ok hr' (by decide +kernel) hB hB' hne) hN.isMinor hN.ne⟩
  obtain ⟨X, hX, rfl⟩ := exists_mask' B
  rw [card_mset_lab]; exact hr' X ((listMatroid_isBase basesX10_ok hX).1 hB)

/-- **Theorem 7, minimality.** A matroid with at most nine elements that has the Kőnig property is strongly base
reorderable. -/
theorem sbro_of_konig_of_card_le_nine {T : Type} [Finite T] [DecidableEq T] {M : Matroid T} (h : M.E.ncard ≤ 9)
    (hM : Konig M) : SBRO M := ((classification (.inr (.inr h))).out 1 2).1 hM

end Trailcore
