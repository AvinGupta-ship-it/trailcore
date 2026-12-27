import Trailcore.Cores

/-!
# Absence of rerouting systems

A test which shows that the bases of a matroid contain no rerouting system on the ground set (Computation 13.4). The
members of the family of valid splits are removed one after another; for each of them a strategy for the choice of
entries leads to a word that is not tame for the remaining family.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

variable {k : ℕ} [NeZero k]

theorem mem_jumps {s : MWord} : ∀ {u v t : MWord} {p q p' q' : ℕ}, s = u ++ (p, q) :: (v ++ (p', q') :: t) →
    u ++ (p, q') :: t ∈ jumps s := by
  have hj : ∀ (p : ℕ) (v t : MWord) (p' q' : ℕ), (p, q') :: t ∈ jumps.jumpFrom p (v ++ (p', q') :: t) := by
    intro p v t p' q'
    induction v with
    | nil => exact List.mem_cons_self
    | cons x v ih => exact List.mem_cons_of_mem _ ih
  induction s with
  | nil => intro u v t p q p' q' h; simp at h
  | cons x s ih =>
    intro u v t p q p' q' h
    rcases u with _ | ⟨y, u⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact List.mem_append_left _ (hj p v t p' q')
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, ih h, rfl⟩)

theorem toWord_append (s t : MWord) : toWord k (s ++ t) = toWord k s ++ toWord k t := List.map_append

/-- A jump of a word on labels is given by a jump of labels. -/
theorem exists_jump {s : MWord} {w : Word (Fin k)} (h : Jump (toWord k s) w) : ∃ s' ∈ jumps s, w = toWord k s' := by
  generalize hs : toWord k s = z at h
  cases h with
  | mk u v t p q p' q' =>
    obtain ⟨u₁, r₁, rfl, rfl, h1⟩ := List.map_eq_append_iff.1 hs
    obtain ⟨⟨a, b⟩, r₂, rfl, h2, h3⟩ := List.map_eq_cons_iff.1 h1
    obtain ⟨v₁, r₃, rfl, rfl, h4⟩ := List.map_eq_append_iff.1 h3
    obtain ⟨⟨a', b'⟩, t₁, rfl, h5, rfl⟩ := List.map_eq_cons_iff.1 h4
    refine ⟨_, mem_jumps (u := u₁) (v := v₁) (t := t₁) rfl, ?_⟩
    cases h2; cases h5
    simp [toWord]

/-- With the flag `true`: the word is not tame. With the flag `false`: neither the word nor any of its shortcuts is
tame. -/
noncomputable def wildB (T X : ℕ) : ℕ → Bool → MWord → Bool :=
  Nat.rec (fun _ _ => false) fun _ rec b s =>
    sel (sel (anyB (rec true) (dels s)) true (sel (bit T (exMask X s)) false (allB (rec false) (jumps s))))
      (sel b true (allB (rec false) (jumps s))) false

omit [NeZero k] in
theorem small_dels {s u : MWord} (hs : Small k s) (hu : u ∈ dels s) : Small k u := by
  have : ∀ x ∈ u, x ∈ s := by
    induction s generalizing u with
    | nil => exact absurd hu List.not_mem_nil
    | cons y s ih =>
      have hmap : ∀ (x : ℕ × ℕ) (r : List MWord), Masks.fold (fun u w => (x :: u) :: w) [] r = r.map (x :: ·) := by
        intro x r
        induction r with
        | nil => rfl
        | cons a r ih => rw [Masks.fold_cons, ih]; rfl
      change u ∈ s :: Masks.fold (fun u w => (y :: u) :: w) [] (dels s) at hu
      rw [hmap] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact fun x hx => List.mem_cons_of_mem _ hx
      · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) hu' x hx)
  exact fun x hx => hs x (this x hx)

/-- A deletion of a word on labels. -/
theorem exists_del {s u : MWord} (hu : u ∈ dels s) : ∃ a x b, s = a ++ x :: b ∧ u = a ++ b := by
  have hmap : ∀ (x : ℕ × ℕ) (r : List MWord), Masks.fold (fun u w => (x :: u) :: w) [] r = r.map (x :: ·) := by
    intro x r
    induction r with
    | nil => rfl
    | cons a r ih => rw [Masks.fold_cons, ih]; rfl
  induction s generalizing u with
  | nil => exact absurd hu List.not_mem_nil
  | cons y s ih =>
    change u ∈ s :: Masks.fold (fun u w => (y :: u) :: w) [] (dels s) at hu
    rw [hmap] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨[], y, _, rfl, rfl⟩
    · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      obtain ⟨a, x, b, rfl, rfl⟩ := ih hu'
      exact ⟨y :: a, x, b, rfl, rfl⟩

theorem wildB_sound {T X : ℕ} (hX : X < 2 ^ k) {C : Set (Finset (Fin k))} (hC : ∀ Y < 2 ^ k, mset (lab k) k Y ∈ C → T.testBit Y = true) :
    ∀ (n : ℕ) (b : Bool) (s : MWord), Small k s → wildB T X n b s = true →
      ¬ Tame C (mset (lab k) k X) (toWord k s) ∧
        (b = false → ∀ w, Shortcut (toWord k s) w → ¬ Tame C (mset (lab k) k X) w) := by
  intro n
  induction n with
  | zero => intro b s _ h; cases h
  | succ n ih =>
    intro b s hs h
    change sel (sel (anyB (wildB T X n true) (dels s)) true (sel (bit T (exMask X s)) false (allB (wildB T X n false) (jumps s))))
      (sel b true (allB (wildB T X n false) (jumps s))) false = true at h
    obtain ⟨h1, h2⟩ := and_sel.1 h
    -- shortcuts begin with a jump
    have hsc : allB (wildB T X n false) (jumps s) = true → ∀ w, Shortcut (toWord k s) w → ¬ Tame C (mset (lab k) k X) w := by
      intro h3 w hw
      have h3 := allB_iff.1 h3
      rcases Relation.TransGen.head'_iff.1 hw with ⟨w', h4, h5⟩
      obtain ⟨s', hs', rfl⟩ := exists_jump h4
      have hs'k : Small k s' := fun x hx => by
        obtain ⟨y, hy, z, hz, rfl⟩ := (jump_of_mem (k := k) hs').2 x hx
        exact ⟨(hs y hy).1, (hs z hz).2⟩
      obtain ⟨h6, h7⟩ := ih false s' hs'k (h3 s' hs')
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h5 with rfl | h8
      · exact h6
      · exact h7 rfl w h8
    constructor
    · intro ht
      rw [sel_eq] at h1
      split_ifs at h1 with h3
      · obtain ⟨u, hu, h4⟩ := anyB_iff.1 h3
        obtain ⟨a, x, c, rfl, rfl⟩ := exists_del hu
        refine (ih true _ (small_dels hs hu) h4).1 ?_
        have h5 : toWord k (a ++ x :: c) = toWord k a ++ (lab k x.1, lab k x.2) :: toWord k c := by
          rw [toWord, List.map_append, List.map_cons]; rfl
        rw [toWord_append]
        cases ht with
        | good _ hdel _ => exact hdel _ _ _ h5
        | short _ _ hdel _ _ => exact hdel _ _ _ h5
      · rw [sel_eq, bit_eq] at h1
        split_ifs at h1 with h4
        cases ht with
        | good _ _ hx =>
          rw [← mset_exMask hs] at hx
          exact h4 (hC _ (exMask_lt hX hs) hx)
        | short _ s' _ hs' ht' => exact hsc h1 s' hs' ht'
    · rintro rfl
      exact hsc h2

/-- The number of a word. -/
noncomputable def wordCode (s : MWord) : ℕ := Masks.fold (fun x r => 256 * r + (16 * x.1 + x.2 + 1)) 0 s

/-- The entry given by a strategy, a list of pairs of numbers of words and entries. -/
noncomputable def answer (Φ : List (ℕ × ℕ)) (c : ℕ) (f : ℕ → Bool) : Bool :=
  Masks.fold (fun a r => sel (a.1.beq c) (f a.2) r) false Φ

theorem answer_true {Φ : List (ℕ × ℕ)} {c : ℕ} {f : ℕ → Bool} (h : answer Φ c f = true) : ∃ p, f p = true := by
  unfold answer at h
  induction Φ with
  | nil => cases h
  | cons a Φ ih =>
    rw [Masks.fold_cons, sel_eq] at h
    split_ifs at h with h1
    · exact ⟨_, h⟩
    · exact ih h

/-- The strategy leads to words that are not tame. -/
noncomputable def beatB (k T X n : ℕ) (Φ : List (ℕ × ℕ)) : ℕ → MWord → Bool :=
  Nat.rec (fun s => wildB T X n true s) fun _ rec s => sel (wildB T X n true s) true
    (answer Φ (wordCode s) fun p => sel (sel (p.blt k) (bit X p) false) (sel (anyB (fun x => x.1.beq p) s) false
      (allB (fun q => sel (bit X q) true (sel (anyB (fun x => x.2.beq q) s) true (rec (s ++ [(p, q)])))) (List.range k))) false)

theorem beatB_sound {T X : ℕ} (hX : X < 2 ^ k) {C : Set (Finset (Fin k))} (hC : ∀ Y < 2 ^ k, mset (lab k) k Y ∈ C → T.testBit Y = true)
    {n : ℕ} {Φ : List (ℕ × ℕ)} : ∀ (d : ℕ) (s : MWord), Small k s → beatB k T X n Φ d s = true →
      ¬ Extendable univ C (mset (lab k) k X) (toWord k s) := by
  have hinj := (labels_lab k).inj
  intro d
  induction d with
  | zero => intro s hs h he; exact (wildB_sound hX hC n true s hs h).1 he.tame
  | succ d ih =>
    intro s hs h he
    change sel (wildB T X n true s) true (answer Φ (wordCode s) fun p => sel (sel (p.blt k) (bit X p) false)
      (sel (anyB (fun x => x.1.beq p) s) false (allB (fun q => sel (bit X q) true (sel (anyB (fun x => x.2.beq q) s) true
        (beatB k T X n Φ d (s ++ [(p, q)])))) (List.range k))) false) = true at h
    rw [sel_eq] at h
    split_ifs at h with h1
    · exact (wildB_sound hX hC n true s hs h1).1 he.tame
    obtain ⟨p, h2⟩ := answer_true h
    obtain ⟨h3, h4⟩ := and_sel.1 h2
    obtain ⟨h5, h6⟩ := and_sel.1 h3
    have hpk := lt_of_blt h5
    rw [sel_eq] at h4
    split_ifs at h4 with h7
    have h8 := allB_iff.1 h4
    have hpX : lab k p ∈ mset (lab k) k X := by
      rw [(labels_lab k).mem_mset_apply hpk, ← bit_eq]; exact h6
    have hps : lab k p ∉ (toWord k s).map Prod.fst := by
      rw [fst_toWord]; intro h9
      obtain ⟨p', hp', h10⟩ := List.mem_map.1 h9
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp'
      have := hinj (hs x hx).1 hpk h10
      exact h7 (anyB_iff.2 ⟨x, hx, by rw [this]; exact Nat.beq_refl p⟩)
    cases he with
    | mk _ _ f hf hext =>
      obtain ⟨h9, h10⟩ := hf _ hpX hps
      have h11 := hext _ hpX hps
      obtain ⟨q, hq, h12⟩ := (labels_lab k).exists_lt (mem_univ (f (lab k p)))
      rw [← h12] at h9 h10 h11
      have h13 := h8 q (List.mem_range.2 hq)
      have h14 : ¬ bit X q = true := by
        rw [bit_eq, ← (labels_lab k).mem_mset_apply hq]; exact (mem_sdiff.1 h9).2
      have h15 : ¬ anyB (fun x : ℕ × ℕ => x.2.beq q) s = true := by
        intro h15
        obtain ⟨x, hx, h16⟩ := anyB_iff.1 h15
        apply h10
        rw [snd_toWord, ← Nat.eq_of_beq_eq_true h16]
        exact List.mem_map_of_mem (List.mem_map_of_mem hx)
      rw [sel_eq, ite_eq_right h14, sel_eq, ite_eq_right h15] at h13
      refine ih _ (fun x hx => ?_) h13 (by rw [toWord_append]; exact h11)
      rcases List.mem_append.1 hx with hx | hx
      · exact hs x hx
      · rw [List.mem_singleton.1 hx]; exact ⟨hpk, hq⟩

/-- All members of the family with characteristic number `T` can be removed. -/
noncomputable def removeB (k n d : ℕ) (l : List (ℕ × List (ℕ × ℕ))) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun T => T.beq 0) (fun a _ rest T =>
    sel (sel (a.1.blt (2 ^ k)) (sel (bit T a.1) (bit T (full k ^^^ a.1)) false) false) (sel (beatB k T a.1 n a.2 d [])
      (force (T ^^^ ((1 <<< a.1) ||| (1 <<< (full k ^^^ a.1)))) fun T' => rest T') false) false) l

theorem removeB_sound {n d : ℕ} {C : Set (Finset (Fin k))} (hC : IsRerouting univ C) : ∀ (l : List (ℕ × List (ℕ × ℕ))) (T : ℕ),
    removeB k n d l T = true → ¬ ∀ Y < 2 ^ k, mset (lab k) k Y ∈ C → T.testBit Y = true := by
  intro l
  induction l with
  | nil =>
    intro T h hT
    obtain ⟨Y, hY⟩ := hC.nonempty
    obtain ⟨X, hX, rfl⟩ := exists_mask' Y
    have := hT X hX hY
    rw [Nat.eq_of_beq_eq_true (show T.beq 0 = true from h)] at this
    simp at this
  | cons a l ih =>
    intro T h hT
    change sel (sel (a.1.blt (2 ^ k)) (sel (bit T a.1) (bit T (full k ^^^ a.1)) false) false) (sel (beatB k T a.1 n a.2 d [])
      (force (T ^^^ ((1 <<< a.1) ||| (1 <<< (full k ^^^ a.1)))) fun T' => removeB k n d l T') false) false = true at h
    obtain ⟨h1, h2⟩ := and_sel.1 h
    obtain ⟨h3, h4⟩ := and_sel.1 h1
    obtain ⟨h5, h6⟩ := and_sel.1 h2
    rw [force_eq] at h6
    have hak := lt_of_blt h3
    have hno : mset (lab k) k a.1 ∉ C := fun h7 =>
      beatB_sound hak hT d [] (fun x hx => absurd hx List.not_mem_nil) h5 (hC.ext _ h7)
    have hno' : mset (lab k) k (full k ^^^ a.1) ∉ C := fun h7 => by
      have h8 := hC.compl _ h7
      rw [mset_compl, sdiff_sdiff_right_self] at h8
      exact hno (by rwa [show (univ : Finset (Fin k)) ⊓ mset (lab k) k a.1 = _ from univ_inter _] at h8)
    refine ih _ h6 fun Y hY hYC => ?_
    have h7 : a.1 ≠ Y := fun e => hno (e ▸ hYC)
    have h8 : full k ^^^ a.1 ≠ Y := fun e => hno' (e ▸ hYC)
    rw [Nat.testBit_xor, Nat.testBit_or, testBit_shiftLeft_one, testBit_shiftLeft_one, decide_eq_false h7,
      decide_eq_false h8, hT Y hY hYC]; rfl

/-- The bases of a matroid given by a list contain no rerouting system on the ground set. In particular the matroid is not
reroutable, if two of its bases are complementary. -/
theorem no_rerouting_of_ok {L : List ℕ} (h : listOk k L = true) {n d : ℕ} {l : List (ℕ × List (ℕ × ℕ))}
    (hl : removeB k n d l (union (splitList k L)) = true) :
    ¬ ∃ C, IsRerouting univ C ∧ ∀ Y ∈ C, (listMatroid k L h).IsBase ((Y : Finset (Fin k)) : Set (Fin k)) := by
  rintro ⟨C, hC, hsub⟩
  refine removeB_sound hC l _ hl fun X hX hXC => (testBit_union _ _).2 ?_
  refine mem_splitList.2 ⟨(listMatroid_isBase h hX).1 (hsub _ hXC), (listMatroid_isBase h (full_xor_lt hX)).1 ?_⟩
  rw [mset_compl]; exact hsub _ (hC.compl _ hXC)

theorem not_reroutable_of_ok {L : List ℕ} (h : listOk k L = true)
    (hno : ¬ ∃ C, IsRerouting univ C ∧ ∀ Y ∈ C, (listMatroid k L h).IsBase ((Y : Finset (Fin k)) : Set (Fin k)))
    {A : ℕ} (hA : A ∈ L ∧ full k ^^^ A ∈ L) : ¬ Reroutable (listMatroid k L h) := by
  intro hr
  have hAk := (listOk_iff h).2.1 A hA.1
  have h1 := (listMatroid_isBase h hAk).2 hA.1
  have h2 := (listMatroid_isBase h (full_xor_lt hAk)).2 hA.2
  rw [mset_compl] at h2
  obtain ⟨C, hsub, hC⟩ := hr _ _ h1 h2
  rw [symmDiff_compl] at hC
  refine hno ⟨C, hC, fun Y hY => ?_⟩
  have h3 := (hsub hY).2.1
  rwa [show mset (lab k) k A ∩ (univ \ mset (lab k) k A) = ∅ from inter_sdiff_self _ _, empty_union] at h3

end Trailcore
