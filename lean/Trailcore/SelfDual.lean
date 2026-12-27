import Trailcore.Cores

/-!
# Identically self-dual matroids of rank at most five

`selfDual_classification`: an identically self-dual matroid of rank at most five has a universally valid pairing, or it is
isomorphic to one of four matroids. These are

* `AG(3,2)`, whose bases are the 4-sets of vectors in the space of binary vectors of length three with sum different from 0;
* the direct sum of `AG(3,2)` and a circuit with two elements;
* `D₁₆₈`, on the points of the Fano plane and three further elements: a basis consists of a triple of points that is not a line
  and two of the further elements, or of the complement of such a triple in the plane and one of them;
* `D₁₈₂`, the spike with legs `{i, i+5}` in which the dependent transversals are those with one or four elements in
  `{0, …, 4}`.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The bases of `AG(3,2)`. -/
def basesAG : List ℕ :=
  [23, 27, 29, 30, 39, 43, 45, 46, 53, 54, 57, 58, 71, 75, 77, 78, 83, 86, 89, 92, 99, 101, 106, 108, 113, 114, 116,
   120, 135, 139, 141, 142, 147, 149, 154, 156, 163, 166, 169, 172, 177, 178, 180, 184, 197, 198, 201, 202, 209,
   210, 212, 216, 225, 226, 228, 232]

/-- The other sets with four elements. -/
def nonbasesAG : List ℕ :=
  [15, 51, 60, 85, 90, 102, 105, 150, 153, 165, 170, 195, 204, 240]

theorem basesAG_ok : listOk 8 basesAG = true := by decide +kernel

/-- The matroid `AG(3,2)`. -/
noncomputable def AG : Matroid (Fin 8) := listMatroid 8 basesAG basesAG_ok

/-- `AG(3,2)` as a pattern. -/
def patAG : Pattern := ⟨8, basesAG, nonbasesAG⟩

instance : NeZero patAG.size := inferInstanceAs (NeZero 8)

theorem AG_describes : Describes patAG AG (lab 8) univ 4 :=
  describes_list (P := patAG) basesAG_ok (by decide +kernel)

/-- The bases of the direct sum of `AG(3,2)` and a circuit with two elements. -/
def basesAGU : List ℕ :=
  [279, 283, 285, 286, 295, 299, 301, 302, 309, 310, 313, 314, 327, 331, 333, 334, 339, 342, 345, 348, 355, 357,
   362, 364, 369, 370, 372, 376, 391, 395, 397, 398, 403, 405, 410, 412, 419, 422, 425, 428, 433, 434, 436, 440,
   453, 454, 457, 458, 465, 466, 468, 472, 481, 482, 484, 488, 535, 539, 541, 542, 551, 555, 557, 558, 565, 566,
   569, 570, 583, 587, 589, 590, 595, 598, 601, 604, 611, 613, 618, 620, 625, 626, 628, 632, 647, 651, 653, 654,
   659, 661, 666, 668, 675, 678, 681, 684, 689, 690, 692, 696, 709, 710, 713, 714, 721, 722, 724, 728, 737, 738,
   740, 744]

/-- The other sets with five elements. -/
def nonbasesAGU : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157,
   158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227,
   229, 230, 233, 234, 236, 241, 242, 244, 248, 271, 307, 316, 341, 346, 358, 361, 406, 409, 421, 426, 451, 460,
   496, 527, 563, 572, 597, 602, 614, 617, 662, 665, 677, 682, 707, 716, 752, 775, 779, 781, 782, 787, 789, 790,
   793, 794, 796, 803, 805, 806, 809, 810, 812, 817, 818, 820, 824, 835, 837, 838, 841, 842, 844, 849, 850, 852,
   856, 865, 866, 868, 872, 880, 899, 901, 902, 905, 906, 908, 913, 914, 916, 920, 929, 930, 932, 936, 944, 961,
   962, 964, 968, 976, 992]

theorem basesAGU_ok : listOk 10 basesAGU = true := by decide +kernel

/-- The matroid the direct sum of `AG(3,2)` and a circuit with two elements. -/
noncomputable def AGU : Matroid (Fin 10) := listMatroid 10 basesAGU basesAGU_ok

/-- The direct sum of `AG(3,2)` and a circuit with two elements as a pattern. -/
def patAGU : Pattern := ⟨10, basesAGU, nonbasesAGU⟩

instance : NeZero patAGU.size := inferInstanceAs (NeZero 10)

theorem AGU_describes : Describes patAGU AGU (lab 10) univ 5 :=
  describes_list (P := patAGU) basesAGU_ok (by decide +kernel)

/-- The bases of `D₁₆₈`. -/
def basesD168 : List ℕ :=
  [143, 151, 155, 158, 171, 173, 174, 179, 181, 182, 185, 188, 199, 203, 205, 213, 214, 217, 218, 220, 227, 229,
   230, 234, 236, 241, 242, 248, 271, 279, 283, 286, 299, 301, 302, 307, 309, 310, 313, 316, 327, 331, 333, 341,
   342, 345, 346, 348, 355, 357, 358, 362, 364, 369, 370, 376, 391, 397, 398, 403, 405, 409, 410, 412, 419, 421,
   422, 425, 426, 434, 436, 440, 451, 454, 457, 458, 460, 465, 466, 468, 481, 484, 488, 496, 527, 535, 539, 542,
   555, 557, 558, 563, 565, 566, 569, 572, 583, 587, 589, 597, 598, 601, 602, 604, 611, 613, 614, 618, 620, 625,
   626, 632, 647, 653, 654, 659, 661, 665, 666, 668, 675, 677, 678, 681, 682, 690, 692, 696, 707, 710, 713, 714,
   716, 721, 722, 724, 737, 740, 744, 752, 775, 781, 782, 787, 789, 793, 794, 796, 803, 805, 806, 809, 810, 818,
   820, 824, 835, 838, 841, 842, 844, 849, 850, 852, 865, 868, 872, 880]

/-- The other sets with five elements. -/
def nonbasesD168 : List ℕ :=
  [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 157, 167, 186, 206,
   211, 233, 244, 285, 295, 314, 334, 339, 361, 372, 395, 406, 428, 433, 453, 472, 482, 541, 551, 570, 590, 595,
   617, 628, 651, 662, 684, 689, 709, 728, 738, 779, 790, 812, 817, 837, 856, 866, 899, 901, 902, 905, 906, 908,
   913, 914, 916, 920, 929, 930, 932, 936, 944, 961, 962, 964, 968, 976, 992]

theorem basesD168_ok : listOk 10 basesD168 = true := by decide +kernel

/-- The matroid `D₁₆₈`. -/
noncomputable def D168 : Matroid (Fin 10) := listMatroid 10 basesD168 basesD168_ok

/-- `D₁₆₈` as a pattern. -/
def patD168 : Pattern := ⟨10, basesD168, nonbasesD168⟩

instance : NeZero patD168.size := inferInstanceAs (NeZero 10)

theorem D168_describes : Describes patD168 D168 (lab 10) univ 5 :=
  describes_list (P := patD168) basesD168_ok (by decide +kernel)

/-- The bases of `D₁₈₂`. -/
def basesD182 : List ℕ :=
  [31, 47, 55, 59, 61, 79, 87, 91, 94, 109, 110, 117, 118, 121, 122, 124, 143, 151, 157, 158, 171, 174, 179, 182,
   185, 186, 188, 203, 205, 211, 213, 217, 218, 220, 233, 234, 236, 241, 242, 244, 248, 271, 283, 285, 286, 295,
   302, 307, 309, 310, 314, 316, 327, 333, 339, 341, 342, 345, 348, 357, 358, 364, 369, 370, 372, 376, 391, 395,
   403, 405, 406, 409, 410, 419, 422, 426, 433, 434, 436, 440, 451, 453, 457, 465, 466, 468, 472, 481, 482, 484,
   488, 535, 539, 541, 542, 551, 555, 557, 558, 566, 570, 572, 583, 587, 589, 590, 597, 601, 604, 613, 614, 617,
   618, 620, 628, 632, 647, 651, 653, 654, 659, 665, 666, 675, 678, 681, 682, 684, 690, 696, 707, 709, 713, 714,
   716, 721, 728, 737, 738, 740, 752, 775, 779, 781, 782, 787, 789, 790, 803, 805, 806, 810, 812, 818, 820, 835,
   837, 838, 841, 844, 849, 852, 865, 866, 872, 880, 899, 901, 902, 905, 906, 913, 914, 929, 932, 936, 944, 962,
   964, 968, 976, 992]

/-- The other sets with five elements. -/
def nonbasesD182 : List ℕ :=
  [62, 93, 103, 107, 115, 155, 167, 173, 181, 199, 206, 214, 227, 229, 230, 279, 299, 301, 313, 331, 334, 346, 355,
   361, 362, 397, 398, 412, 421, 425, 428, 454, 458, 460, 496, 527, 563, 565, 569, 595, 598, 602, 611, 625, 626,
   661, 662, 668, 677, 689, 692, 710, 722, 724, 744, 793, 794, 796, 809, 817, 824, 842, 850, 856, 868, 908, 916,
   920, 930, 961]

theorem basesD182_ok : listOk 10 basesD182 = true := by decide +kernel

/-- The matroid `D₁₈₂`. -/
noncomputable def D182 : Matroid (Fin 10) := listMatroid 10 basesD182 basesD182_ok

/-- `D₁₈₂` as a pattern. -/
def patD182 : Pattern := ⟨10, basesD182, nonbasesD182⟩

instance : NeZero patD182.size := inferInstanceAs (NeZero 10)

theorem D182_describes : Describes patD182 D182 (lab 10) univ 5 :=
  describes_list (P := patD182) basesD182_ok (by decide +kernel)

/-- Exclusive or of the numbers in a set. -/
def xorSum (X : ℕ) : ℕ := ((List.range 8).filter fun i => X.testBit i).foldr (· ^^^ ·) 0

/-- The lines of the Fano plane with points `0, …, 6`. -/
def fano : List ℕ := (List.range 7).map fun i => (1 <<< i) ||| (1 <<< ((i + 1) % 7)) ||| (1 <<< ((i + 3) % 7))

theorem basesAG_spec : ∀ X < 256, X ∈ basesAG ↔ pop 8 X = 4 ∧ xorSum X ≠ 0 := by decide +kernel

theorem basesAGU_spec : ∀ X < 1024, X ∈ basesAGU ↔ X % 256 ∈ basesAG ∧ (X / 256 = 1 ∨ X / 256 = 2) := by decide +kernel

theorem basesD168_spec : ∀ X < 1024, X ∈ basesD168 ↔
    (pop 7 (X % 128) = 3 ∧ X % 128 ∉ fano ∧ pop 3 (X / 128) = 2) ∨
      (pop 7 (127 ^^^ X % 128) = 3 ∧ 127 ^^^ X % 128 ∉ fano ∧ pop 3 (X / 128) = 1) := by decide +kernel

theorem basesD182_spec : ∀ X < 1024, X ∈ basesD182 ↔ pop 10 X = 5 ∧ pop 5 (X % 32 &&& X / 32) < 2 ∧
    (X % 32 &&& X / 32 ≠ 0 ∨ (pop 5 (X % 32) ≠ 1 ∧ pop 5 (X % 32) ≠ 4)) := by decide +kernel

/-! ### The exceptions have the stated properties -/

/-- The bases are closed under complement, and no pairing of the ground set is universally valid. -/
def IsExceptional {k : ℕ} (M : Matroid (Fin k)) : Prop :=
  (∀ B : Finset (Fin k), M.IsBase (B : Set (Fin k)) → M.IsBase ((univ \ B : Finset (Fin k)) : Set (Fin k))) ∧
    ¬ ∃ σ, UniversallyValid univ {X : Finset (Fin k) | M.IsBase X} σ

/-- A test for matroids given by lists. -/
theorem selfDual_no_pairing_of_ok {k : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) (hsd : allB (fun X => bit (union L) (full k ^^^ X)) L = true)
    {n : ℕ} (hi : irrOk k (union L) n (List.range k) [0] = true) :
    IsExceptional (listMatroid k L h) := by
  constructor
  · intro B hB
    obtain ⟨X, hX, rfl⟩ := exists_mask' B
    have h1 := allB_iff.1 hsd X ((listMatroid_isBase h hX).1 hB)
    rw [bit_eq, testBit_union] at h1
    rw [← mset_compl]; exact (listMatroid_isBase h (full_xor_lt hX)).2 h1
  · rintro ⟨σ, -, h2, h3, h4⟩
    have hl : ∀ i (hi : i < k), lab k i = ⟨i, hi⟩ := fun i hi => Fin.ext (Nat.mod_eq_of_lt hi)
    let τ : ℕ → ℕ := fun i => (σ (lab k i) : Fin k)
    have hτ : ∀ i, lab k (τ i) = σ (lab k i) := fun i => hl _ (σ (lab k i)).2
    obtain ⟨t, ht, X, hX1, hX2, hX3⟩ := hitOk_sound τ n _ _ hi List.nodup_range fun i hi => by
      have hi := List.mem_range.1 hi
      refine ⟨List.mem_range.2 (σ (lab k i)).2, ?_, fun h => ?_⟩
      · change ((σ (lab k (τ i)) : Fin k) : ℕ) = i
        rw [hτ, h2 _ (mem_univ _), hl i hi]
      · exact h3 (lab k i) (mem_univ _) (Fin.ext ((show ((σ (lab k i) : Fin k) : ℕ) = i from h).trans (by rw [hl i hi])))
    have hXk : X < 2 ^ k := Nat.lt_pow_two_of_testBit _ fun i hi => by
      cases h' : X.testBit i
      · rfl
      · have := List.mem_range.1 (hX1 i h'); omega
    have hXt : ∀ p, p ∈ mset (lab k) k X ↔ σ p ∉ mset (lab k) k X := fun p => by
      obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ p)
      rw [← hτ, (labels_lab k).mem_mset_apply hi, (labels_lab k).mem_mset_apply (σ (lab k i)).2,
        hX2 i (List.mem_range.2 hi), Bool.not_eq_true]
    have h5 := h4 _ (subset_univ _) fun p _ => hXt p
    have h6 := h4 (univ \ mset (lab k) k X) (subset_univ _) fun p _ => by
      have := hXt p
      simp only [mem_sdiff, mem_univ, true_and, not_not]; tauto
    rw [← mset_compl] at h6
    rw [List.mem_singleton.1 ht, Nat.zero_or, sel_eq, bit_eq, bit_eq, (testBit_union _ _).2 ((listMatroid_isBase h hXk).1 h5),
      (testBit_union _ _).2 ((listMatroid_isBase h (full_xor_lt hXk)).1 h6)] at hX3
    exact absurd hX3 (by simp)

theorem AG_exceptional : IsExceptional AG := selfDual_no_pairing_of_ok basesAG_ok (n := 5) (by decide +kernel) (by decide +kernel)
theorem AGU_exceptional : IsExceptional AGU := selfDual_no_pairing_of_ok basesAGU_ok (n := 6) (by decide +kernel) (by decide +kernel)
theorem D168_exceptional : IsExceptional D168 := selfDual_no_pairing_of_ok basesD168_ok (n := 6) (by decide +kernel) (by decide +kernel)
theorem D182_exceptional : IsExceptional D182 := selfDual_no_pairing_of_ok basesD182_ok (n := 6) (by decide +kernel) (by decide +kernel)

/-- A test for a minor `M(K₄)` of a matroid given by a list: contract the elements of the mask `C` and keep the elements in the
list `l`. -/
theorem hasMinorIso_MK4_of_ok {k : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) (C : ℕ) (l : List ℕ)
    (h1 : (placeOk k 6 C l && C.blt (2 ^ k) && patK4.ins.all (fun X => bit (union L) (img l X ||| C)) &&
      patK4.outs.all (fun X => (img l X ||| C).blt (2 ^ k) && !bit (union L) (img l X ||| C))) = true) :
    HasMinorIso (listMatroid k L h) MK4 := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bit_eq] at h1
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h1
  by_contra hno
  refine fam_avoids MK4_describes (labels_lab k) (disjoint_empty_left _) (Set.subset_univ _) hno C l h2 (lt_of_blt h3)
    ⟨fun X hX => ?_, fun X hX h' => ?_⟩
  · have h6 := (testBit_union _ _).1 (h4 X hX)
    simp only [fam, empty_union]
    exact (listMatroid_isBase h ((listOk_iff h).2.1 _ h6)).2 h6
  · simp only [fam, empty_union] at h'
    have h6 := (testBit_union _ _).2 ((listMatroid_isBase h (lt_of_blt (h5 X hX).1)).1 h')
    rw [(h5 X hX).2] at h6; cases h6

theorem AG_minor : HasMinorIso AG MK4 := hasMinorIso_MK4_of_ok basesAG_ok 1 [1, 2, 4, 3, 5, 6] (by decide +kernel)
theorem AGU_minor : HasMinorIso AGU MK4 := hasMinorIso_MK4_of_ok basesAGU_ok 257 [1, 2, 4, 3, 5, 6] (by decide +kernel)
theorem D168_minor : HasMinorIso D168 MK4 := hasMinorIso_MK4_of_ok basesD168_ok 129 [1, 2, 3, 5, 8, 4] (by decide +kernel)
theorem D182_minor : HasMinorIso D182 MK4 := hasMinorIso_MK4_of_ok basesD182_ok 3 [2, 3, 7, 9, 5, 4] (by decide +kernel)

/-- A matroid with a minor `M(K₄)` does not have the Kőnig property and is not base-orderable. -/
theorem HasMinorIso.not_konig {T : Type} [Finite T] {M : Matroid T} (h : HasMinorIso M MK4) : ¬ Konig M :=
  fun h' => h'.not_hasMinorIso (fun h'' => MK4_not_konigN (h'' 2)) h

/-! ### The classification -/

/-- One set of each complementary pair of sets with four elements, in the order used for symmetry breaking. -/
def half4 : List ℕ :=
  [23, 27, 29, 225, 39, 43, 45, 209, 71, 75, 77, 177, 135, 139, 141, 113, 15, 51, 53, 201, 57, 197, 195, 83, 85, 169,
   89, 165, 163, 99, 101, 153, 105, 149, 147]

/-- One set of each complementary pair of sets with five elements, in the order used for symmetry breaking. -/
def half5 : List ℕ :=
  [47, 55, 59, 61, 961, 79, 87, 91, 93, 929, 143, 151, 155, 157, 865, 271, 279, 283, 285, 737, 527, 535, 539, 541,
   481, 31, 103, 107, 109, 913, 115, 117, 905, 121, 901, 899, 167, 171, 173, 849, 179, 181, 841, 185, 837, 835, 199,
   203, 205, 817, 211, 213, 809, 217, 805, 803, 227, 229, 793, 233, 789, 787, 241, 781, 779, 775, 295, 299, 301, 721,
   307, 309, 713, 313, 709, 707, 327, 331, 333, 689, 339, 341, 681, 345, 677, 675, 355, 357, 665, 361, 661, 659, 369,
   653, 651, 647, 391, 395, 397, 625, 403, 405, 617, 409, 613, 611, 419, 421, 601, 425, 597, 595, 433, 589, 587, 583,
   451, 453, 569, 457, 565, 563, 465, 557, 555, 551]

/-- The data of the statements. -/
def selfDualRules (ρ : ℕ) (ord : List ℕ) (pats : List Pattern) : Rules :=
  ⟨2 * ρ, [(1 <<< ρ) - 1, ((1 <<< ρ) - 1) <<< ρ], pats, true, ord, [], true⟩

load_refutation SelfDual1 "data/selfdual1.txt"
load_refutation SelfDual2 "data/selfdual2.txt"
load_refutation SelfDual3 "data/selfdual3.txt"
load_refutation SelfDual4 "data/selfdual4.txt"
load_refutation SelfDual5 "data/selfdual5.txt"

theorem selfDual1 (φ : ℕ → Prop) : ¬ Model (selfDualRules 1 [] []) φ :=
  Rules.no_model (gs := SelfDual1.gens) SelfDual1.refuted (by decide +kernel) (by decide +kernel) φ
theorem selfDual2 (φ : ℕ → Prop) : ¬ Model (selfDualRules 2 [] []) φ :=
  Rules.no_model (gs := SelfDual2.gens) SelfDual2.refuted (by decide +kernel) (by decide +kernel) φ
theorem selfDual3 (φ : ℕ → Prop) : ¬ Model (selfDualRules 3 [] []) φ :=
  Rules.no_model (gs := SelfDual3.gens) SelfDual3.refuted (by decide +kernel) (by decide +kernel) φ
theorem selfDual4 (φ : ℕ → Prop) : ¬ Model (selfDualRules 4 half4 [patAG]) φ :=
  Rules.no_model (gs := SelfDual4.gens) SelfDual4.refuted (by decide +kernel) (by decide +kernel) φ
theorem selfDual5 (φ : ℕ → Prop) : ¬ Model (selfDualRules 5 half5 [patAGU, patD168, patD182]) φ :=
  Rules.no_model (gs := SelfDual5.gens) SelfDual5.refuted (by decide +kernel)
    (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel) rfl)) φ

/-- A minor with as many elements as the matroid is the matroid itself. -/
theorem HasMinorIso.eq_map {T T' : Type} [Finite T] {M : Matroid T} {N : Matroid T'} (h : HasMinorIso M N)
    (hc : M.E.ncard = N.E.ncard) : ∃ (f : T' → T) (hf : Set.InjOn f N.E), M = N.map f hf := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨f, hf, (h.eq_of_ground_subset ?_)⟩
  refine (Set.eq_of_subset_of_ncard_le h.subset ?_ (Set.toFinite _)).ge
  rw [Matroid.map_ground, hf.ncard_image, hc]

/-- **Identically self-dual matroids of rank at most five.** Let the bases of a matroid with at most ten elements be closed
under complement. Then its ground set has a pairing all transversals of which are bases, or the matroid is isomorphic to
`AG(3,2)`, to the direct sum of `AG(3,2)` and a circuit with two elements, to `D₁₆₈` or to `D₁₈₂`. -/
theorem selfDual_classification {T : Type} [Finite T] [DecidableEq T] {N : Matroid T} {S : Finset T} (hS : N.E = S)
    (hsd : ∀ B : Finset T, N.IsBase (B : Set T) → N.IsBase ((S \ B : Finset T) : Set T)) (hc : #S ≤ 10) :
    (∃ σ, UniversallyValid S {X : Finset T | N.IsBase X} σ) ∨
      (∃ f hf, N = AG.map f hf) ∨ (∃ f hf, N = AGU.map f hf) ∨ (∃ f hf, N = D168.map f hf) ∨ ∃ f hf, N = D182.map f hf := by
  classical
  obtain ⟨B₀, hB₀⟩ := N.exists_isBase
  obtain ⟨B, rfl⟩ : ∃ B : Finset T, (B : Set T) = B₀ := ⟨(Set.toFinite B₀).toFinset, by simp⟩
  have hBS : B ⊆ S := by have := hB₀.subset_ground; rw [hS] at this; exact_mod_cast this
  have hB' := hsd B hB₀
  have hinter : B ∩ (S \ B) = ∅ := inter_sdiff_self _ _
  have hsymm : symmDiff B (S \ B) = S := by
    ext t; have := @hBS t; simp only [mem_symmDiff, mem_sdiff]; tauto
  by_cases hR : ∃ σ, UniversallyValid S {X : Finset T | N.IsBase X} σ
  · exact .inl hR
  right
  have hR' : ¬ ∃ σ, UniversallyValid (symmDiff B (S \ B)) (splits N B (S \ B)) σ := by
    rintro ⟨σ, h1, h2, h3, h4⟩
    rw [hsymm] at h1 h2 h3 h4
    refine hR ⟨σ, h1, h2, h3, fun X hX hσ => ?_⟩
    have := (h4 X hX hσ).2.1
    rwa [hinter, empty_union] at this
  have hsd' : ∀ Y ⊆ symmDiff B (S \ B), N.IsBase ((B ∩ (S \ B) ∪ Y : Finset T) : Set T) →
      N.IsBase ((B ∩ (S \ B) ∪ (symmDiff B (S \ B) \ Y) : Finset T) : Set T) := by
    intro Y _ hY
    rw [hinter, empty_union] at hY ⊢
    rw [hsymm]; exact hsd Y hY
  have hZ : Disjoint (B ∩ (S \ B)) (symmDiff B (S \ B)) := by rw [hinter]; exact disjoint_empty_left _
  have hSE : ((symmDiff B (S \ B) : Finset T) : Set T) ⊆ N.E := by rw [hsymm, hS]
  have hcard : #S = 2 * #B := by
    have h1 := hB₀.ncard_eq_ncard_of_isBase hB'
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h1
    have h2 := card_sdiff_add_card_eq_card hBS
    omega
  have hE : N.E.ncard = #S := by rw [hS, Set.ncard_coe_finset]
  have model : ∀ (ord : List ℕ) (pats : List Pattern), 0 < #B →
      (∀ P ∈ pats, ∀ e, Labels e (2 * #B) (symmDiff B (S \ B)) → Avoids (2 * #B) (fam N (B ∩ (S \ B)) e (2 * #B)) P) →
      ∃ φ, Model (selfDualRules #B ord pats) φ := fun ord pats h hp =>
    exists_model (R := selfDualRules #B ord pats) hB₀ hB' h (by rw [hsymm, hcard]) rfl rfl (fun _ => hsd')
      (fun X hX => by simpa [selfDualRules] using hX) (fun _ => hR') hp
  have hle : #B ≤ 5 := by omega
  generalize hρ : #B = ρ at hle model hcard
  interval_cases ρ
  · -- the empty matroid
    obtain rfl : S = ∅ := card_eq_zero.1 (by omega)
    refine absurd ⟨id, by simp, by simp, by simp, fun X hX _ => ?_⟩ hR
    obtain rfl := subset_empty.1 hX
    obtain rfl := card_eq_zero.1 hρ
    exact hB₀
  · obtain ⟨φ, h⟩ := model [] [] (by norm_num) (by simp); exact absurd h (selfDual1 φ)
  · obtain ⟨φ, h⟩ := model [] [] (by norm_num) (by simp); exact absurd h (selfDual2 φ)
  · obtain ⟨φ, h⟩ := model [] [] (by norm_num) (by simp); exact absurd h (selfDual3 φ)
  · by_contra hno
    have h1 : ¬ HasMinorIso N AG := fun h => hno (.inl (h.eq_map (by rw [hE, hcard]; simp [AG])))
    obtain ⟨φ, h⟩ := model half4 [patAG] (by norm_num) (by
      intro P hP e he
      rw [List.mem_singleton.1 hP]; exact fam_avoids AG_describes he hZ hSE h1)
    exact selfDual4 φ h
  · by_contra hno
    rw [not_or, not_or, not_or] at hno
    obtain ⟨-, n1, n2, n3⟩ := hno
    have h1 : ¬ HasMinorIso N AGU := fun h => n1 (h.eq_map (by rw [hE, hcard]; simp [AGU]))
    have h2 : ¬ HasMinorIso N D168 := fun h => n2 (h.eq_map (by rw [hE, hcard]; simp [D168]))
    have h3 : ¬ HasMinorIso N D182 := fun h => n3 (h.eq_map (by rw [hE, hcard]; simp [D182]))
    obtain ⟨φ, h⟩ := model half5 [patAGU, patD168, patD182] (by norm_num) (by
      intro P hP e he
      rcases (by simpa using hP : P = patAGU ∨ P = patD168 ∨ P = patD182) with rfl | rfl | rfl
      · exact fam_avoids AGU_describes he hZ hSE h1
      · exact fam_avoids D168_describes he hZ hSE h2
      · exact fam_avoids D182_describes he hZ hSE h3)
    exact selfDual5 φ h

end Trailcore
