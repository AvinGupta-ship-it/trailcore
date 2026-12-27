import Trailcore.Proper
import Trailcore.Infinite

/-!
# Classification in small rank, and excluded minors

* `classification`: Theorem 6 for matroids of rank or corank at most four or with at most nine elements.
* `excludedMinor_rank_le_four`: Corollary 6.2.
* `F1`, …, `F4`: four matroids of rank five that are excluded minors for the Kőnig property
  (Computation 12.1).
-/

namespace Trailcore

open Masks Trailcore.Sat Finset
open scoped Matroid

/-- **Theorem 6.** Let `M` be a finite matroid with rank at most four, or corank at most four, or at most
nine elements. The Kőnig property, strong base reorderability and the absence of minors isomorphic to
`M(K₄)` and `J` are equivalent. -/
theorem classification {T : Type} [Finite T] [DecidableEq T] {M : Matroid T}
    (h : (∃ B, M.IsBase B ∧ B.ncard ≤ 4) ∨ (∃ B, M.IsBase B ∧ (M.E \ B).ncard ≤ 4) ∨ M.E.ncard ≤ 9) :
    [Konig M, SBRO M, ¬ HasMinorIso M MK4 ∧ ¬ HasMinorIso M MJ].TFAE := by
  have hs : ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) → #(symmDiff B B') ≤ 8 := by
    intro B B' hB hB'
    have h0 : #B = #B' := by
      have := hB.ncard_eq_ncard_of_isBase hB'
      rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
    have h1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
      rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
    have h2 := card_sdiff_add_card_inter B B'
    have h3 := card_sdiff_add_card_inter B' B
    rw [inter_comm] at h3
    rcases h with ⟨C, hC, h4⟩ | ⟨C, hC, h4⟩ | h4
    · have := hB.ncard_eq_ncard_of_isBase hC
      rw [Set.ncard_coe_finset] at this; omega
    · have h5 := hB.ncard_eq_ncard_of_isBase hC
      have h6 := Set.ncard_sdiff_add_ncard_of_subset hC.subset_ground (Set.toFinite _)
      have h7 := Set.ncard_sdiff_add_ncard_of_subset hB.subset_ground (Set.toFinite _)
      have h8 : #(B' \ B) ≤ (M.E \ (B : Set T)).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
        have := mem_sdiff.1 (mem_coe.1 ht)
        exact ⟨hB'.subset_ground this.1, this.2⟩
      omega
    · have h5 : #(symmDiff B B') ≤ M.E.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
        rcases mem_symmDiff.1 (mem_coe.1 ht) with h | h
        · exact hB.subset_ground h.1
        · exact hB'.subset_ground h.1
      omega
  tfae_have 1 → 3 := fun h =>
    ⟨h.not_hasMinorIso fun h => MK4_not_konigN (h 2), h.not_hasMinorIso fun h => MJ_not_konigN (h 2)⟩
  tfae_have 3 → 2 := fun h => sbro_of_no_minor h.1 h.2 hs
  tfae_have 2 → 1 := fun h => h.konig
  tfae_finish

/-- **Theorem 6 for binary and ternary matroids.** For a class of matroids in which the absence of minors isomorphic to
`M(K₄)` and `J` implies strong base reorderability, the three conditions are equivalent. For binary and ternary matroids the
hypothesis is Theorem 7 of Bérczi and Schwarcz. -/
theorem classification_of_exclusion {T : Type} [Finite T] [DecidableEq T] {M : Matroid T}
    (h : ¬ HasMinorIso M MK4 ∧ ¬ HasMinorIso M MJ → SBRO M) :
    [Konig M, SBRO M, ¬ HasMinorIso M MK4 ∧ ¬ HasMinorIso M MJ].TFAE := by
  tfae_have 1 → 3 := fun h =>
    ⟨h.not_hasMinorIso fun h => MK4_not_konigN (h 2), h.not_hasMinorIso fun h => MJ_not_konigN (h 2)⟩
  tfae_have 3 → 2 := h
  tfae_have 2 → 1 := fun h => h.konig
  tfae_finish

/-- The implications of Theorem 6 that hold for all finite matroids. -/
theorem no_minor_of_konig {T : Type} [Finite T] {M : Matroid T} (h : Konig M) :
    ¬ HasMinorIso M MK4 ∧ ¬ HasMinorIso M MJ :=
  ⟨h.not_hasMinorIso fun h => MK4_not_konigN (h 2), h.not_hasMinorIso fun h => MJ_not_konigN (h 2)⟩

/-- `Q` is an excluded minor for the class of matroids with the Kőnig property. -/
def IsExcludedMinorKonig {T : Type} (Q : Matroid T) : Prop := ¬ Konig Q ∧ ∀ N, N <m Q → Konig N

/-- **Corollary 6.2, first part.** An excluded minor of rank at most four for the class of strongly base
reorderable matroids is isomorphic to `M(K₄)` or to `J`. -/
theorem excludedMinor_rank_le_four {T : Type} [Finite T] [DecidableEq T] {Q : Matroid T}
    (hQ : IsExcludedMinorSBRO Q) (hr : ∃ B, Q.IsBase B ∧ B.ncard ≤ 4) :
    (∃ (f : Fin 6 → T) (hf : Set.InjOn f MK4.E), MK4.map f hf = Q) ∨
      ∃ (f : Fin 8 → T) (hf : Set.InjOn f MJ.E), MJ.map f hf = Q := by
  have key : ∀ {T' : Type} {N : Matroid T'}, ¬ Konig N → HasMinorIso Q N →
      ∃ (f : T' → T) (hf : Set.InjOn f N.E), N.map f hf = Q := by
    rintro T' N hN ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    by_contra hne
    exact hN ((hQ.2 _ ⟨h, fun h' => hne (h.antisymm h')⟩).konig).of_map
  by_contra hc
  rw [not_or] at hc
  have h3 : ¬ HasMinorIso Q MK4 ∧ ¬ HasMinorIso Q MJ :=
    ⟨fun h => hc.1 (key (fun h => MK4_not_konigN (h 2)) h), fun h => hc.2 (key (fun h => MJ_not_konigN (h 2)) h)⟩
  exact hQ.1 (((classification (.inl hr)).out 2 3).2 h3)

/-- A matroid given by a list that is not strongly base reorderable and all of whose proper block minors are
reducible is an excluded minor. -/
theorem excluded_sbro_of_ok {k r : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) (hk : k = 2 * r)
    (hr : allB (fun X => (pop k X).beq r) L = true) (hm : minorsOk k r L = true)
    (hN : ¬ SBRO (listMatroid k L h)) : IsExcludedMinorSBRO (listMatroid k L h) := by
  have hr' : ∀ X ∈ L, pop k X = r := fun X hX => Nat.eq_of_beq_eq_true (allB_iff.1 hr X hX)
  exact ⟨hN, fun N hN => sbro_of_proper (r := r) (by rw [Fintype.card_fin, hk]) (fun B hB => by
      obtain ⟨X, hX, rfl⟩ := exists_mask' B
      rw [card_mset_lab]; exact hr' X ((listMatroid_isBase h hX).1 hB))
    (fun B B' hB hB' hne => proper_of_ok h hr' hm hB hB' hne) hN.isMinor hN.ne⟩

/-- A matroid given by a list that fails the Kőnig property and all of whose proper block minors are
reducible is an excluded minor for both classes. -/
theorem excluded_of_ok {k r : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) (hk : k = 2 * r)
    (hr : allB (fun X => (pop k X).beq r) L = true) (hm : minorsOk k r L = true)
    (hN : ¬ KonigN (indepSys (listMatroid k L h)) 2) :
    IsExcludedMinorSBRO (listMatroid k L h) ∧ IsExcludedMinorKonig (listMatroid k L h) := by
  have hN' : ¬ Konig (listMatroid k L h) := fun h => hN (h 2)
  have hS := excluded_sbro_of_ok h hk hr hm fun h => hN' h.konig
  exact ⟨hS, hN', fun N hN => (hS.2 N hN).konig⟩

/-- **Corollary 6.2, second part**, and Theorem 5 for `M(K₄)`: it is an excluded minor for both classes. -/
theorem MK4_excluded : IsExcludedMinorSBRO MK4 ∧ IsExcludedMinorKonig MK4 :=
  excluded_of_ok (k := patK4.size) (r := 3) patK4_ok rfl (by decide +kernel) (by decide +kernel) MK4_not_konigN

/-- `J` is an excluded minor for both classes. -/
theorem MJ_excluded : IsExcludedMinorSBRO MJ ∧ IsExcludedMinorKonig MJ :=
  excluded_of_ok (k := patJ.size) (r := 4) patJ_ok rfl (by decide +kernel) (by decide +kernel) MJ_not_konigN

/-! ### Four excluded minors of rank five -/

/-- The bases of `F1`, as bit masks. -/
def basesF1 : List ℕ :=
  [31, 55, 61, 79, 93, 103, 109, 117, 143, 151, 155, 157, 158, 167, 173, 179, 181, 182, 185, 188, 199, 203, 206, 213,
   217, 220, 227, 229, 230, 233, 236, 241, 244, 285, 286, 309, 310, 316, 333, 334, 348, 357, 358, 364, 372, 397, 398,
   405, 406, 409, 410, 412, 421, 422, 428, 433, 434, 436, 440, 453, 454, 457, 458, 460, 468, 472, 481, 482, 484, 488,
   496, 539, 541, 563, 565, 569, 587, 589, 601, 611, 613, 617, 625, 651, 653, 659, 661, 665, 666, 668, 675, 677, 681,
   689, 690, 692, 696, 707, 709, 713, 714, 716, 721, 728, 737, 738, 740, 744, 752, 793, 794, 796, 817, 818, 820, 824,
   841, 842, 844, 856, 865, 866, 868, 872, 880, 905, 906, 908, 913, 914, 916, 920, 929, 930, 932, 936, 961, 962, 964,
   968, 976, 992]

theorem basesF1_ok : listOk 10 basesF1 = true := by decide +kernel

/-- The matroid `F1`: rank five, ten elements, 142 bases. -/
noncomputable def F1 : Matroid (Fin 10) := listMatroid 10 basesF1 basesF1_ok

/-- `F1` is an excluded minor for strong base reorderability and for the Kőnig property. -/
theorem F1_excluded : IsExcludedMinorSBRO F1 ∧ IsExcludedMinorKonig F1 :=
  excluded_of_ok (r := 5) basesF1_ok rfl (by decide +kernel) (by decide +kernel)
    (not_konigN_of_ok basesF1_ok (Cs := [159, 993, 438, 970, 596, 42]) (A := 31)
      (ps := [(1, 7), (2, 5), (3, 8), (6, 9)]) (by decide +kernel) (by decide +kernel))

/-- The bases of `F2`, as bit masks. -/
def basesF2 : List ℕ :=
  [31, 47, 59, 61, 79, 87, 91, 94, 103, 107, 109, 110, 115, 117, 121, 122, 124, 143, 158, 171, 173, 174, 186, 188,
   199, 203, 206, 214, 218, 227, 229, 230, 233, 234, 236, 242, 244, 248, 271, 279, 283, 286, 295, 299, 301, 302, 307,
   309, 313, 314, 316, 327, 331, 334, 355, 357, 361, 362, 364, 391, 395, 406, 410, 419, 421, 422, 425, 426, 434, 436,
   440, 454, 458, 482, 484, 488, 527, 535, 539, 541, 542, 551, 555, 557, 558, 563, 565, 569, 570, 572, 583, 587, 589,
   590, 597, 601, 604, 611, 613, 618, 620, 625, 632, 647, 651, 653, 662, 666, 668, 675, 677, 678, 681, 682, 684, 690,
   692, 696, 709, 710, 713, 714, 716, 724, 728, 737, 738, 740, 744, 752, 781, 789, 793, 796, 805, 809, 812, 817, 824,
   837, 841, 844, 865, 872, 901, 905, 916, 920, 929, 932, 936, 944, 964, 968, 992]

theorem basesF2_ok : listOk 10 basesF2 = true := by decide +kernel

/-- The matroid `F2`: rank five, ten elements, 155 bases. -/
noncomputable def F2 : Matroid (Fin 10) := listMatroid 10 basesF2 basesF2_ok

/-- `F2` is an excluded minor for strong base reorderability and for the Kőnig property. -/
theorem F2_excluded : IsExcludedMinorSBRO F2 ∧ IsExcludedMinorKonig F2 :=
  excluded_of_ok (r := 5) basesF2_ok rfl (by decide +kernel) (by decide +kernel)
    (not_konigN_of_ok basesF2_ok (Cs := [111, 952, 543, 427, 220, 868]) (A := 31)
      (ps := [(2, 9), (3, 4), (5, 8), (6, 7)]) (by decide +kernel) (by decide +kernel))

/-- The bases of `F3`, as bit masks. -/
def basesF3 : List ℕ :=
  [31, 47, 55, 59, 62, 79, 87, 91, 94, 110, 118, 122, 143, 151, 157, 171, 173, 174, 179, 181, 182, 185, 188, 203, 205,
   206, 211, 213, 214, 217, 220, 234, 236, 242, 244, 248, 283, 286, 299, 302, 307, 310, 331, 334, 339, 342, 346, 362,
   370, 395, 398, 403, 406, 409, 412, 425, 428, 433, 436, 457, 458, 460, 465, 466, 468, 472, 488, 496, 527, 541, 542,
   551, 555, 557, 558, 565, 566, 569, 570, 572, 583, 587, 589, 590, 597, 598, 601, 602, 604, 614, 618, 620, 628, 632,
   647, 653, 654, 661, 662, 668, 675, 677, 678, 681, 682, 684, 689, 690, 692, 696, 707, 709, 710, 713, 714, 721, 722,
   724, 728, 738, 740, 744, 752, 779, 782, 793, 794, 796, 803, 806, 809, 810, 812, 817, 818, 820, 835, 838, 841, 842,
   844, 849, 850, 852, 856, 866, 872, 880, 899, 902, 905, 906, 908, 913, 914, 916, 920, 929, 932, 936, 944, 961, 962,
   964, 968, 976, 992]

theorem basesF3_ok : listOk 10 basesF3 = true := by decide +kernel

/-- The matroid `F3`: rank five, ten elements, 167 bases. -/
noncomputable def F3 : Matroid (Fin 10) := listMatroid 10 basesF3 basesF3_ok

/-- `F3` is an excluded minor for strong base reorderability and for the Kőnig property. -/
theorem F3_excluded : IsExcludedMinorSBRO F3 ∧ IsExcludedMinorKonig F3 :=
  excluded_of_ok (r := 5) basesF3_ok rfl (by decide +kernel) (by decide +kernel)
    (not_konigN_of_ok basesF3_ok (Cs := [559, 977, 124, 910, 230, 154, 312]) (A := 31)
      (ps := [(1, 2), (4, 7), (5, 9), (6, 8)]) (by decide +kernel) (by decide +kernel))

/-- The bases of `F4`, as bit masks. -/
def basesF4 : List ℕ :=
  [31, 47, 55, 59, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 151, 158, 167, 174, 179,
   182, 186, 199, 206, 211, 213, 214, 218, 220, 227, 229, 234, 236, 241, 242, 244, 248, 271, 279, 285, 295, 299, 301,
   302, 307, 309, 310, 313, 316, 327, 331, 334, 339, 341, 342, 345, 348, 355, 357, 358, 361, 362, 364, 370, 372, 376,
   391, 398, 405, 406, 412, 419, 421, 422, 426, 428, 433, 434, 436, 440, 451, 454, 458, 465, 466, 468, 472, 481, 482,
   484, 488, 496, 535, 539, 551, 555, 566, 570, 583, 587, 595, 597, 598, 601, 602, 611, 613, 614, 617, 618, 626, 628,
   632, 659, 662, 666, 675, 678, 682, 690, 707, 710, 714, 721, 722, 724, 728, 737, 738, 740, 744, 752, 775, 779, 787,
   789, 793, 803, 805, 806, 809, 810, 818, 820, 824, 838, 842, 850, 852, 856, 866, 868, 872, 899, 902, 906, 913, 914,
   916, 920, 929, 930, 932, 936, 944, 962, 976, 992]

theorem basesF4_ok : listOk 10 basesF4 = true := by decide +kernel

/-- The matroid `F4`: rank five, ten elements, 173 bases. -/
noncomputable def F4 : Matroid (Fin 10) := listMatroid 10 basesF4 basesF4_ok

/-- `F4` is an excluded minor for strong base reorderability and for the Kőnig property. -/
theorem F4_excluded : IsExcludedMinorSBRO F4 ∧ IsExcludedMinorKonig F4 :=
  excluded_of_ok (r := 5) basesF4_ok rfl (by decide +kernel) (by decide +kernel)
    (not_konigN_of_ok basesF4_ok (Cs := [95, 931, 500, 634, 430, 524]) (A := 31)
      (ps := [(2, 4), (3, 6), (5, 8), (7, 9)]) (by decide +kernel) (by decide +kernel))

end Trailcore
