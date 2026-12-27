import Trailcore.ListBlock
import Trailcore.Minors

/-!
# Proper block minors of matroids given by lists

`minorsOk` tests that all block minors with a nonempty contraction set and of rank at least three have a
universally valid pairing. Together with the unconditional statement for rank at most two this gives strong
base reorderability of all proper minors.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset
open scoped Matroid

/-- Block minors of rank at most two always have a universally valid pairing. -/
theorem exists_universallyValid_two {T : Type} [DecidableEq T] {M : Matroid T} {B B' : Finset T}
    (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) (hc : #(symmDiff B B') ≤ 4) :
    ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ := by
  by_contra hR
  have h0 : #B = #B' := by
    have := hB.ncard_eq_ncard_of_isBase hB'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  have h1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
    rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
  have h2 := card_sdiff_add_card_inter B B'
  have h3 := card_sdiff_add_card_inter B' B
  rw [inter_comm] at h3
  obtain ⟨ρ, hρ⟩ : ∃ ρ, #(symmDiff B B') = 2 * ρ := ⟨#(B \ B'), by omega⟩
  let R : ℕ → Rules := fun ρ => ⟨2 * ρ, [(1 <<< ρ) - 1, ((1 <<< ρ) - 1) <<< ρ], [], true, [], [], false⟩
  have model : 0 < ρ → ∃ φ, Model (R ρ) φ := fun h =>
    exists_model (R := R ρ) hB hB' h hρ rfl rfl (fun h => absurd h (by simp [R])) (fun X hX => by simpa [R] using hX) (fun _ => hR)
      fun P hP => absurd hP List.not_mem_nil
  have hρ4 : ρ ≤ 2 := by omega
  interval_cases ρ
  · have : symmDiff B B' = ∅ := card_eq_zero.1 hρ
    have hBB : B = B' := symmDiff_eq_bot.1 this
    refine hR ⟨id, ?_⟩
    rw [this]
    refine ⟨by simp, by simp, by simp, fun X hX _ => ?_⟩
    obtain rfl := subset_empty.1 hX
    subst hBB
    exact ⟨empty_subset _, by simpa using hB, by simpa [symmDiff_self] using hB⟩
  · obtain ⟨φ, h⟩ := model (by norm_num)
    exact Rules.no_model (gs := Rank1.gens) Rank1.refuted (by decide +kernel) (by decide +kernel) φ h
  · obtain ⟨φ, h⟩ := model (by norm_num)
    exact Rules.no_model (gs := Rank2.gens) Rank2.refuted (by decide +kernel) (by decide +kernel) φ h

section list
variable {k : ℕ} [NeZero k] {L : List ℕ}

/-- The entries of `l` are the members of `S`, each once. -/
noncomputable def listSetOk (k S : ℕ) (l : List ℕ) : Bool := sel ((union l).beq S) (l.length.beq (pop k S)) false

theorem listSetOk_iff {S : ℕ} (hS : S < 2 ^ k) {l : List ℕ} (h : listSetOk k S l = true) :
    l.Nodup ∧ (∀ i, i ∈ l ↔ S.testBit i = true) ∧ ∀ i ∈ l, i < k := by
  unfold listSetOk at h
  rw [and_sel] at h
  have h1 := Nat.eq_of_beq_eq_true h.1
  have h2 := Nat.eq_of_beq_eq_true h.2
  have h3 : ∀ i, i ∈ l ↔ S.testBit i = true := fun i => by rw [← h1, testBit_union]
  have h4 : ∀ i ∈ l, i < k := fun i hi => by
    by_contra hc
    have := (h3 i).1 hi
    rw [Nat.testBit_lt_two_pow (hS.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at this
    cases this
  refine ⟨?_, h3, h4⟩
  rw [List.nodup_iff_length_dedup_eq, h2, ← List.card_toFinset, ← card_mset_lab]
  unfold mset
  rw [card_image_of_injOn fun i hi j hj h => (labels_lab k).inj (mem_range.1 (mem_filter.1 hi).1)
    (mem_range.1 (mem_filter.1 hj).1) h]
  congr 1; ext i; rw [List.mem_toFinset, h3, mem_filter, mem_range]
  exact ⟨fun h => ⟨h4 i ((h3 i).2 h), h⟩, fun h => h.2⟩

/-- All pairings of a list; the first argument bounds the depth. -/
noncomputable def pairLists : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, l => List.rec [[]] (fun a l _ =>
      Masks.fold (fun b r => Masks.fold (fun p r => (a :: b :: p) :: r) r (pairLists n (l.erase b))) [] l) l

/-- The members of a mask as a list. -/
noncomputable def elems (k S : ℕ) : List ℕ := Masks.fold (fun i r => sel (bit S i) (i :: r) r) [] (List.range k)

/-- For the contraction set `Z` and the ground set `S` there is a pairing all of whose transversals are bases,
or no valid split. -/
noncomputable def pairedOk (k : ℕ) (L : List ℕ) (T Z S : ℕ) : Bool :=
  sel (anyB (fun p => sel (sel (listSetOk k S p) ((p.length % 2).beq 0) false)
      (allB (fun X => bit T (Z ||| X)) (transversals p)) false) (pairLists k (elems k S))) true
    (allB (fun A => sel (sel ((Z &&& A).beq Z) ((A &&& (Z ||| S)).beq A) false) (!bit T (Z ||| (S ^^^ (S &&& A)))) true) L)

/-- All sets with `n` elements from a list. -/
noncomputable def choose : List ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | [], _ + 1 => []
  | a :: l, n + 1 => Masks.fold (fun X r => (X ||| (1 <<< a)) :: r) (choose l (n + 1)) (choose l n)

theorem mem_choose : ∀ (l : List ℕ) (n X : ℕ), l.Nodup → (∀ i, X.testBit i = true → i ∈ l) →
    (l.filter fun i => X.testBit i).length = n → X ∈ choose l n
  | l, 0, X, _, h1, h2 => by
    have : X = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit]
      cases hi : X.testBit i
      · rfl
      · have h3 : i ∈ l.filter fun i => X.testBit i := List.mem_filter.2 ⟨h1 i hi, hi⟩
        rw [List.length_eq_zero_iff.1 h2] at h3
        exact absurd h3 List.not_mem_nil
    rw [this]; unfold choose; exact List.mem_singleton.2 rfl
  | [], n + 1, X, _, _, h2 => by simp at h2
  | a :: l, n + 1, X, hnd, h1, h2 => by
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 hnd
    unfold choose
    have hfold : ∀ (r l' : List ℕ), X ∈ Masks.fold (fun X r => (X ||| (1 <<< a)) :: r) r l' ↔
        (∃ Y ∈ l', X = Y ||| (1 <<< a)) ∨ X ∈ r := by
      intro r l'
      induction l' with
      | nil => simp
      | cons Y l' ih =>
        rw [Masks.fold_cons, List.mem_cons, ih]
        simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    rw [hfold]
    cases ha : X.testBit a
    · right
      refine mem_choose l (n + 1) X h4 (fun i hi => ?_) ?_
      · rcases List.mem_cons.1 (h1 i hi) with rfl | h
        · rw [ha] at hi; cases hi
        · exact h
      · rwa [List.filter_cons, ha] at h2
    · left
      have hbit : ∀ i, (X ^^^ (1 <<< a)).testBit i = true ↔ X.testBit i = true ∧ i ≠ a := by
        intro i
        rw [Nat.testBit_xor, testBit_shiftLeft_one]
        by_cases h : a = i
        · subst h; simp [ha]
        · simp [h, Ne.symm h]
      refine ⟨X ^^^ (1 <<< a), mem_choose l n _ h4 (fun i hi => ?_) ?_, ?_⟩
      · obtain ⟨h5, h6⟩ := (hbit i).1 hi
        rcases List.mem_cons.1 (h1 i h5) with rfl | h
        · exact absurd rfl h6
        · exact h
      · rw [List.filter_cons, ha, ite_eq_left rfl, List.length_cons] at h2
        have : (l.filter fun i => (X ^^^ (1 <<< a)).testBit i) = l.filter fun i => X.testBit i := by
          apply List.filter_congr
          intro i hi
          rw [Bool.eq_iff_iff, hbit]
          exact and_iff_left fun h => h3 (h ▸ hi)
        rw [this]; omega
      · apply Nat.eq_of_testBit_eq; intro i
        rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, hbit, testBit_shiftLeft_one, decide_eq_true_eq]
        constructor
        · intro h; by_cases h5 : a = i
          · exact .inr h5
          · exact .inl ⟨h, Ne.symm h5⟩
        · rintro (h | rfl)
          · exact h.1
          · exact ha

theorem mem_choose_elems {k X S n : ℕ} (hS : ∀ i, X.testBit i = true → S.testBit i = true) (hX : X < 2 ^ k)
    (hn : pop k X = n) : X ∈ choose (elems k S) n := by
  have he : elems k S = (List.range k).filter fun i => S.testBit i := by
    unfold elems
    generalize List.range k = l
    induction l with
    | nil => rfl
    | cons a l ih => rw [Masks.fold_cons, ih, sel_eq, bit_eq, List.filter_cons]
  rw [he]
  refine mem_choose _ _ _ (List.nodup_range.filter _) (fun i hi => ?_) ?_
  · rw [List.mem_filter, List.mem_range]
    refine ⟨?_, hS i hi⟩
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hi
    cases hi
  · rw [← hn, List.filter_filter]
    have h2 : ∀ l : List ℕ, Masks.fold (fun i r => sel (bit X i) (r + 1) r) 0 l = (l.filter fun i => X.testBit i).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [Masks.fold_cons, ih, sel_eq, bit_eq, List.filter_cons]; split_ifs <;> simp
    rw [pop, h2]
    congr 1
    apply List.filter_congr
    intro i _
    cases h : X.testBit i
    · rfl
    · rw [hS i h]; rfl

/-- The test for all block minors of rank at least three with nonempty contraction set, for a matroid of rank
`r` on `2 r` elements. -/
noncomputable def minorsOk (k r : ℕ) (L : List ℕ) : Bool :=
  force (union L) fun T => allB (fun z => sel (z.beq 0) true
    (allB (fun Z => allB (fun S => pairedOk k L T Z S) (choose (elems k (full k ^^^ Z)) (2 * (r - z))))
      (choose (List.range k) z))) (List.range (r - 2))

theorem paired_of_ok (h : listOk k L = true) {Z S : ℕ} (hZ : Z < 2 ^ k) (hS : S < 2 ^ k) (hZS : Z &&& S = 0)
    (hok : pairedOk k L (union L) Z S = true) {B B' : Finset (Fin k)}
    (hB : (listMatroid k L h).IsBase (B : Set (Fin k))) (hB' : (listMatroid k L h).IsBase (B' : Set (Fin k)))
    (h1 : B ∩ B' = mset (lab k) k Z) (h2 : symmDiff B B' = mset (lab k) k S) :
    ∃ σ, UniversallyValid (symmDiff B B') (splits (listMatroid k L h) B B') σ := by
  have mem := fun {X i : ℕ} (hi : i < k) => (labels_lab k).mem_mset_apply (X := X) hi
  have hd : ∀ i, Z.testBit i = true → S.testBit i = true → False := fun i h3 h4 => by
    have : (Z &&& S).testBit i = false := by rw [hZS]; exact Nat.zero_testBit i
    rw [Nat.testBit_and, h3, h4] at this; cases this
  unfold pairedOk at hok
  rw [sel_eq] at hok
  split_ifs at hok with h3
  · obtain ⟨p, _, h4⟩ := anyB_iff.1 h3
    rw [and_sel, and_sel] at h4
    obtain ⟨⟨h5, h6⟩, h7⟩ := h4
    obtain ⟨hnd, hmem, hlt⟩ := listSetOk_iff hS h5
    have h7 := allB_iff.1 h7
    obtain ⟨σ, s1, s2, s3, s4⟩ := exists_pairing (S := symmDiff B B') (e := lab k) hnd (Nat.eq_of_beq_eq_true h6)
      (fun i hi j hj h' => (labels_lab k).inj (hlt i hi) (hlt j hj) h')
      (fun t => by
        obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
        rw [h2, mem hi, ← hmem]
        exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨j, hj, h'⟩ => (labels_lab k).inj (hlt j hj) hi h' ▸ hj⟩)
      (P := fun Y => (listMatroid k L h).IsBase ((B ∩ B' ∪ Y : Finset (Fin k)) : Set (Fin k))) (fun X hX => by
        have h8 := h7 X hX
        rw [bit_eq, testBit_union] at h8
        have h9 := (listMatroid_isBase h ((listOk_iff h).2.1 _ h8)).2 h8
        convert h9 using 2
        rw [h1]
        -- transversals consist of members of the list
        have sub : ∀ (l : List ℕ) (X : ℕ), X ∈ transversals l → ∀ i, X.testBit i = true → i ∈ l := by
          intro l
          induction l using List.twoStepInduction with
          | nil => intro X hX i hi; rw [List.mem_singleton.1 hX] at hi; simp at hi
          | singleton a => intro X hX i hi; rw [List.mem_singleton.1 hX] at hi; simp at hi
          | cons_cons a b l ih _ =>
            intro X hX i hi
            obtain ⟨x, hx, h' | h'⟩ := mem_transversals_cons.1 hX <;> rw [h', Nat.testBit_or, Bool.or_eq_true,
              testBit_shiftLeft_one, decide_eq_true_eq] at hi <;> rcases hi with hi | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih x hx i hi))
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih x hx i hi))
            · exact List.mem_cons_of_mem _ List.mem_cons_self
        ext t
        obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
        rw [mem_union, mem hi, mem hi, Nat.testBit_or, Bool.or_eq_true]
        refine or_congr_right ?_
        simp only [mem_image, mem_filter, List.mem_toFinset]
        exact ⟨fun ⟨j, ⟨hj, h'⟩, e⟩ => (labels_lab k).inj (hlt j hj) hi e ▸ h', fun h' => ⟨i, ⟨sub p X hX i h', h'⟩, rfl⟩⟩)
    exact ⟨σ, s1, s2, s3, fun Y hY hYσ => ⟨hY, s4 Y hY hYσ⟩⟩
  · -- there is a valid split, namely the one given by the two bases
    exfalso
    obtain ⟨A, hA, rfl⟩ := exists_mask' B
    have hAL := (listMatroid_isBase h hA).1 hB
    have h4 := allB_iff.1 hok A hAL
    have bB : ∀ i < k, A.testBit i = true ↔ (Z.testBit i = true ∨ (S.testBit i = true ∧ lab k i ∉ B')) := by
      intro i hi
      have h5 := Finset.ext_iff.1 h1 (lab k i)
      have h6 := Finset.ext_iff.1 h2 (lab k i)
      rw [mem_inter, mem hi, mem hi] at h5
      rw [mem_symmDiff, mem hi, mem hi] at h6
      tauto
    have hbig : ∀ X < 2 ^ k, ∀ i, ¬ i < k → X.testBit i = false := fun X hX i hi =>
      Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))
    have c1 : Z &&& A = Z := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < k
      · cases h5 : Z.testBit i
        · rfl
        · rw [(bB i hi).2 (.inl h5)]; rfl
      · rw [hbig Z hZ i hi]; rfl
    have c2 : A &&& (Z ||| S) = A := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_or]
      by_cases hi : i < k
      · cases h5 : A.testBit i
        · rfl
        · rcases (bB i hi).1 h5 with h6 | h6
          · rw [h6]; rfl
          · rw [h6.1, Bool.or_true]; rfl
      · rw [hbig A hA i hi]; rfl
    rw [sel_eq, c1, c2, sel_eq] at h4
    simp only [Nat.beq_refl, ite_true, Bool.not_eq_true', bit_eq] at h4
    -- the second basis
    have hlt' : Z ||| (S ^^^ (S &&& A)) < 2 ^ k :=
      Nat.or_lt_two_pow hZ (Nat.xor_lt_two_pow hS (Nat.and_lt_two_pow _ hA))
    have c3 : B' = mset (lab k) k (Z ||| (S ^^^ (S &&& A))) := by
      ext t
      obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
      have h5 := Finset.ext_iff.1 h1 (lab k i)
      have h6 := Finset.ext_iff.1 h2 (lab k i)
      rw [mem_inter, mem hi, mem hi] at h5
      rw [mem_symmDiff, mem hi, mem hi] at h6
      rw [mem hi, Nat.testBit_or, testBit_diff]
      cases h7 : Z.testBit i <;> cases h8 : S.testBit i <;> cases h9 : A.testBit i <;>
        simp only [h7, h8, h9, Bool.false_eq_true, true_and, false_and, and_true, and_false, not_true, not_false_eq_true,
          or_false, false_or, iff_true, iff_false, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
          Bool.and_true, Bool.and_false, Bool.and_self] at h5 h6 ⊢ <;> tauto
    rw [c3] at hB'
    have := (listMatroid_isBase h hlt').1 hB'
    rw [← testBit_union, h4] at this
    cases this

/-- If the test succeeds, all block minors with nonempty contraction set have a universally valid pairing. -/
theorem proper_of_ok (h : listOk k L = true) {r : ℕ} (hr : ∀ X ∈ L, pop k X = r)
    (hok : minorsOk k r L = true) {B B' : Finset (Fin k)} (hB : (listMatroid k L h).IsBase (B : Set (Fin k)))
    (hB' : (listMatroid k L h).IsBase (B' : Set (Fin k))) (hne : (B ∩ B').Nonempty) :
    ∃ σ, UniversallyValid (symmDiff B B') (splits (listMatroid k L h) B B') σ := by
  have card : ∀ {B : Finset (Fin k)}, (listMatroid k L h).IsBase (B : Set (Fin k)) → #B = r := fun {B} hB => by
    obtain ⟨X, hX, rfl⟩ := exists_mask' B
    rw [card_mset_lab]; exact hr X ((listMatroid_isBase h hX).1 hB)
  have h1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
    rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
  have h2 := card_sdiff_add_card_inter B B'
  have h3 := card_sdiff_add_card_inter B' B
  rw [inter_comm] at h3
  have h4 := card hB
  have h5 := card hB'
  have h6 := card_pos.2 hne
  by_cases hsmall : #(symmDiff B B') ≤ 4
  · exact exists_universallyValid_two hB hB' hsmall
  obtain ⟨Z, hZ, hZ'⟩ := exists_mask' (B ∩ B')
  obtain ⟨S, hS, hS'⟩ := exists_mask' (symmDiff B B')
  have pZ : pop k Z = #(B ∩ B') := by rw [← card_mset_lab, hZ']
  have pS : pop k S = #(symmDiff B B') := by rw [← card_mset_lab, hS']
  have hZS : Z &&& S = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases hi : i < k
    · cases h7 : Z.testBit i <;> cases h8 : S.testBit i <;> try rfl
      have h9 := ((labels_lab k).mem_mset_apply hi).2 h7
      have h10 := ((labels_lab k).mem_mset_apply hi).2 h8
      rw [hZ', mem_inter] at h9
      rw [hS', mem_symmDiff] at h10
      tauto
    · rw [Nat.testBit_lt_two_pow (hZ.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]; rfl
  unfold minorsOk at hok
  rw [force_eq] at hok
  have h7 := allB_iff.1 hok (pop k Z) (List.mem_range.2 (by omega))
  have c1 : ¬ (pop k Z).beq 0 = true := fun h => by have := Nat.eq_of_beq_eq_true h; omega
  rw [sel_eq, ite_eq_right c1] at h7
  have small : ∀ X < 2 ^ k, ∀ i, X.testBit i = true → i < k := fun X hX i hi => by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hi
    cases hi
  have e0 : elems k (full k) = List.range k := by
    have : ∀ l : List ℕ, (∀ i ∈ l, i < k) → Masks.fold (fun i r => sel (bit (full k) i) (i :: r) r) [] l = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro h
        rw [Masks.fold_cons, ih fun i hi => h i (List.mem_cons_of_mem _ hi), sel_eq, bit_eq, full, testBit_full,
          decide_eq_true (h a List.mem_cons_self)]; rfl
    exact this _ fun i hi => List.mem_range.1 hi
  have h8 := allB_iff.1 (allB_iff.1 h7 Z (e0 ▸ mem_choose_elems (S := full k) (fun i hi => by
    rw [full, testBit_full, decide_eq_true (small Z hZ i hi)]) hZ rfl)) S (mem_choose_elems (fun i hi => by
      rw [full_xor_testBit (small S hS i hi)]
      cases h9 : Z.testBit i
      · rfl
      · have : (Z &&& S).testBit i = false := by rw [hZS]; exact Nat.zero_testBit i
        rw [Nat.testBit_and, h9, hi] at this; cases this) hS (by rw [pS, pZ]; omega))
  exact paired_of_ok h hZ hS hZS h8 hB hB' hZ'.symm hS'.symm

end list

/-- If all block minors with nonempty contraction set of a matroid of rank `r` with `2 r` elements have a
universally valid pairing, all proper minors are strongly base reorderable. -/
theorem sbro_of_proper {T : Type} [Fintype T] [DecidableEq T] {M : Matroid T} {r : ℕ}
    (hk : Fintype.card T = 2 * r) (hr : ∀ B : Finset T, M.IsBase (B : Set T) → #B = r)
    (h : ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) → (B ∩ B').Nonempty →
      ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ) {N : Matroid T} (hN : N ≤m M) (hne : N ≠ M) :
    SBRO N := by
  classical
  rw [sbro_iff_reducible]
  intro B B' hB hB'
  obtain ⟨K, hd, hK⟩ := exists_basis_minor hN
  lift K to Finset T using Set.toFinite K
  have b1 : ∀ X : Finset T, N.IsBase (X : Set T) ↔ (X : Set T) ⊆ N.E ∧ M.IsBase ((X ∪ K : Finset T) : Set T) :=
    fun X => by rw [hK, coe_union]
  have hB1 := (b1 B).1 hB
  have hB1' := (b1 B').1 hB'
  have hKB : ∀ t ∈ K, t ∉ N.E := fun t ht h' => Set.disjoint_left.1 hd ht h'
  have e1 : (B ∪ K) ∩ (B' ∪ K) = B ∩ B' ∪ K := by ext t; simp only [mem_inter, mem_union]; tauto
  have e2 : symmDiff (B ∪ K) (B' ∪ K) = symmDiff B B' := by
    ext t
    have h1 : t ∈ B → t ∉ K := fun h1 h2 => hKB t h2 (hB1.1 h1)
    have h2 : t ∈ B' → t ∉ K := fun h1 h2 => hKB t h2 (hB1'.1 h1)
    simp only [mem_symmDiff, mem_union]; tauto
  have hinter : ((B ∪ K) ∩ (B' ∪ K)).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, e1, union_eq_empty] at hc
    -- the minor has all elements
    apply hne
    refine (hN.eq_of_ground_subset ?_).symm
    have h1 := hr _ hB1.2
    have h2 := hr _ hB1'.2
    rw [hc.2, union_empty] at h1 h2
    have h3 : B ∪ B' = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hc.1)]; omega
    intro t _
    have : t ∈ B ∪ B' := by rw [h3]; exact mem_univ t
    rcases mem_union.1 this with h4 | h4
    · exact hB1.1 h4
    · exact hB1'.1 h4
  obtain ⟨σ, s1, s2, s3, s4⟩ := h _ _ hB1.2 hB1'.2 hinter
  rw [e2] at s1 s2 s3 s4
  refine ⟨σ, s1, s2, s3, fun X hX hXσ => ?_⟩
  obtain ⟨_, h1, h2⟩ := s4 X hX hXσ
  rw [e1, e2] at h2
  rw [e1] at h1
  have hsub : ∀ Y ⊆ symmDiff B B', ((B ∩ B' ∪ Y : Finset T) : Set T) ⊆ N.E := by
    intro Y hY t ht
    rcases mem_union.1 (mem_coe.1 ht) with h3 | h3
    · exact hB1.1 (mem_inter.1 h3).1
    · rcases mem_symmDiff.1 (hY h3) with h4 | h4
      · exact hB1.1 h4.1
      · exact hB1'.1 h4.1
  refine ⟨hX, (b1 _).2 ⟨hsub X hX, ?_⟩, (b1 _).2 ⟨hsub _ sdiff_subset, ?_⟩⟩
  · convert h1 using 2; ext t; simp only [mem_union]; tauto
  · convert h2 using 2; ext t; simp only [mem_union]; tauto

end Trailcore
