import Trailcore.Excluded
import Trailcore.Core

/-!
# Tests for rerouting systems

A family of sets, given by bit masks, is a rerouting system if at every member `X` there are, for every
first entry `a`, exits `φ_a(p)` for all entries `p` such that the words that use these exits are tame.
The test `reroutingOk` checks this. It is applied to families inside the valid splits of a matroid.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- A word on labels. -/
abbrev MWord := List (ℕ × ℕ)

section
variable {k : ℕ} [NeZero k]

/-- The word on `Fin k`. -/
def toWord (k : ℕ) [NeZero k] (s : MWord) : Word (Fin k) := s.map (Prod.map (lab k) (lab k))

theorem fst_toWord (s : MWord) : (toWord k s).map Prod.fst = (s.map Prod.fst).map (lab k) := by
  simp [toWord, List.map_map, Function.comp_def]

theorem snd_toWord (s : MWord) : (toWord k s).map Prod.snd = (s.map Prod.snd).map (lab k) := by
  simp [toWord, List.map_map, Function.comp_def]

/-- The exchange on masks. -/
noncomputable def exMask (X : ℕ) (s : MWord) : ℕ :=
  (X ^^^ (X &&& Masks.fold (fun x r => r ||| (1 <<< x.1)) 0 s)) ||| Masks.fold (fun x r => r ||| (1 <<< x.2)) 0 s

theorem testBit_exMask {X : ℕ} {s : MWord} {i : ℕ} : (exMask X s).testBit i = true ↔
    (X.testBit i = true ∧ ∀ x ∈ s, x.1 ≠ i) ∨ ∃ x ∈ s, x.2 = i := by
  unfold exMask
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_diff, Bool.and_eq_true, testBit_fold' (fun x : ℕ × ℕ => x.2)]
  refine or_congr_left (and_congr_right fun _ => ?_)
  rw [Bool.not_eq_true', ← Bool.not_eq_true, testBit_fold' (fun x : ℕ × ℕ => x.1)]
  push Not; rfl

/-- All labels of the word are smaller than `k`. -/
def Small (k : ℕ) (s : MWord) : Prop := ∀ x ∈ s, x.1 < k ∧ x.2 < k

theorem mset_exMask {X : ℕ} {s : MWord} (hs : Small k s) :
    mset (lab k) k (exMask X s) = exch (mset (lab k) k X) (toWord k s) := by
  ext t
  obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
  have hinj := (labels_lab k).inj
  rw [(labels_lab k).mem_mset_apply hi, testBit_exMask]
  unfold exch
  rw [mem_union, mem_sdiff, (labels_lab k).mem_mset_apply hi, fst_toWord, snd_toWord, List.mem_toFinset,
    List.mem_toFinset]
  refine or_congr (and_congr_right fun _ => ?_) ?_
  · constructor
    · intro h h'
      obtain ⟨p, hp, e⟩ := List.mem_map.1 h'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact h x hx (hinj (hs x hx).1 hi e)
    · rintro h x hx rfl; exact h (List.mem_map_of_mem (List.mem_map_of_mem hx))
  · constructor
    · rintro ⟨x, hx, rfl⟩; exact List.mem_map_of_mem (List.mem_map_of_mem hx)
    · intro h'
      obtain ⟨p, hp, e⟩ := List.mem_map.1 h'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact ⟨x, hx, hinj (hs x hx).2 hi e⟩

/-- All words obtained by deleting one pass. -/
noncomputable def dels (s : MWord) : List MWord := List.rec [] (fun x l r => l :: Masks.fold (fun u w => (x :: u) :: w) [] r) s

theorem mem_dels {s : MWord} : ∀ {u v : MWord} {x : ℕ × ℕ}, s = u ++ x :: v → u ++ v ∈ dels s := by
  have hmap : ∀ (x : ℕ × ℕ) (r : List MWord), Masks.fold (fun u w => (x :: u) :: w) [] r = r.map (x :: ·) := by
    intro x r
    induction r with
    | nil => rfl
    | cons a r ih => rw [Masks.fold_cons, ih]; rfl
  induction s with
  | nil => intro u v x h; simp at h
  | cons y s ih =>
    intro u v x h
    change u ++ v ∈ s :: Masks.fold (fun u w => (y :: u) :: w) [] (dels s)
    rw [hmap]
    rcases u with _ | ⟨y', u⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      rw [h.2]; exact List.mem_cons_self
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨u ++ v, ih h, rfl⟩)

/-- All words obtained by one jump. -/
def jumps : MWord → List MWord
  | [] => []
  | (p, q) :: s => (jumpFrom p s) ++ (jumps s).map ((p, q) :: ·)
where
  /-- Replace a first pass with entry `p` and a beginning of the word by one pass. -/
  jumpFrom (p : ℕ) : MWord → List MWord
  | [] => []
  | (_, q') :: s => ((p, q') :: s) :: jumpFrom p s

theorem Jump.cons {P : Type*} {s s' : Word P} (x : P × P) (h : Jump s s') : Jump (x :: s) (x :: s') := by
  cases h with
  | mk u v t p q p' q' => exact Jump.mk (x :: u) v t p q p' q'

theorem jump_of_mem {s s' : MWord} (h : s' ∈ jumps s) : Jump (toWord k s) (toWord k s') ∧ (∀ x ∈ s', ∃ y ∈ s, ∃ z ∈ s,
    x = (y.1, z.2)) := by
  have hj : ∀ (p : ℕ) (s : MWord), ∀ s' ∈ jumps.jumpFrom p s, ∃ v p' q' t, s = v ++ (p', q') :: t ∧ s' = (p, q') :: t := by
    intro p s
    induction s with
    | nil => intro s' h; exact absurd h List.not_mem_nil
    | cons x s ih =>
      obtain ⟨p₁, q₁⟩ := x
      intro s' h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨[], p₁, q₁, s, rfl, rfl⟩
      · obtain ⟨v, p', q', t, h1, h2⟩ := ih s' h
        exact ⟨(p₁, q₁) :: v, p', q', t, by rw [h1]; rfl, h2⟩
  induction s generalizing s' with
  | nil => exact absurd h List.not_mem_nil
  | cons x s ih =>
    obtain ⟨p, q⟩ := x
    unfold jumps at h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨v, p', q', t, rfl, rfl⟩ := hj p s s' h
      constructor
      · have := Jump.mk (P := Fin k) [] (toWord k v) (toWord k t) (lab k p) (lab k q) (lab k p') (lab k q')
        simpa [toWord] using this
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨(p, q), List.mem_cons_self, (p', q'), by simp, rfl⟩
        · exact ⟨x, by simp [hx], x, by simp [hx], rfl⟩
    · obtain ⟨s'', hs'', rfl⟩ := List.mem_map.1 h
      obtain ⟨h1, h2⟩ := ih hs''
      constructor
      · exact h1.cons (lab k p, lab k q)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, List.mem_cons_self, _, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, z, hz, e⟩ := h2 x hx
          exact ⟨y, List.mem_cons_of_mem _ hy, z, List.mem_cons_of_mem _ hz, e⟩

/-- Words obtained by one or more jumps. -/
def shorts : ℕ → MWord → List MWord
  | 0, _ => []
  | n + 1, s => (jumps s).flatMap fun s' => s' :: shorts n s'

theorem shortcut_of_mem : ∀ (n : ℕ) {s s' : MWord}, s' ∈ shorts n s → Shortcut (toWord k s) (toWord k s') ∧
    (Small k s → Small k s')
  | 0, _, _, h => absurd h List.not_mem_nil
  | n + 1, s, s', h => by
    unfold shorts at h
    obtain ⟨s₁, h1, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨h3, h4⟩ := jump_of_mem (k := k) h1
    have h5 : Small k s → Small k s₁ := fun hs x hx => by
      obtain ⟨y, hy, z, hz, rfl⟩ := h4 x hx
      exact ⟨(hs y hy).1, (hs z hz).2⟩
    rcases List.mem_cons.1 h2 with rfl | h2
    · exact ⟨.single h3, h5⟩
    · obtain ⟨h6, h7⟩ := shortcut_of_mem n h2
      exact ⟨Relation.TransGen.head h3 h6, fun hs => h7 (h5 hs)⟩

/-- A test for tame words; the first argument bounds the length. -/
noncomputable def tameB (T X : ℕ) : ℕ → MWord → Bool
  | 0, _ => false
  | n + 1, s => sel (allB (tameB T X n) (dels s)) (sel (bit T (exMask X s)) true (anyB (tameB T X n) (shorts n s))) false

/-- The family with the characteristic number `T`. -/
def famT (k : ℕ) [NeZero k] (T : ℕ) : Set (Finset (Fin k)) :=
  {Y | ∃ X < 2 ^ k, T.testBit X = true ∧ Y = mset (lab k) k X}

omit [NeZero k] in
theorem exMask_lt {X : ℕ} (hX : X < 2 ^ k) {s : MWord} (hs : Small k s) : exMask X s < 2 ^ k := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  cases h : (exMask X s).testBit i
  · rfl
  · rcases testBit_exMask.1 h with ⟨h1, _⟩ | ⟨x, hx, rfl⟩
    · rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) hi))] at h1; cases h1
    · have := (hs x hx).2; omega

theorem exch_mem_famT {T X : ℕ} (hX : X < 2 ^ k) {s : MWord} (hs : Small k s) (h : bit T (exMask X s) = true) :
    exch (mset (lab k) k X) (toWord k s) ∈ famT k T :=
  ⟨_, exMask_lt hX hs, by rw [← bit_eq]; exact h, (mset_exMask hs).symm⟩

theorem tame_of_ok {T X : ℕ} (hX : X < 2 ^ k) : ∀ (n : ℕ) (s : MWord), Small k s → tameB T X n s = true →
    Tame (famT k T) (mset (lab k) k X) (toWord k s)
  | 0, _, _, h => by cases h
  | n + 1, s, hs, h => by
    unfold tameB at h
    rw [and_sel] at h
    have hdel : ∀ u x v, toWord k s = u ++ x :: v → Tame (famT k T) (mset (lab k) k X) (u ++ v) := by
      intro u x v e
      obtain ⟨u', w, h1, h2, h3⟩ := List.map_eq_append_iff.1 e
      obtain ⟨x', v', h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
      subst h4
      have h7 := mem_dels h1
      have := tame_of_ok hX n _ (fun y hy => hs y (by
        rw [h1]; rcases List.mem_append.1 hy with hy | hy
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy))) (allB_iff.1 h.1 _ h7)
      rw [← h2, ← h6]; unfold toWord at this; rwa [List.map_append] at this
    have h2 := h.2
    rw [sel_eq] at h2
    split_ifs at h2 with h3
    · exact .good _ hdel (exch_mem_famT hX hs h3)
    · obtain ⟨s', hs', h4⟩ := anyB_iff.1 h2
      obtain ⟨h5, h6⟩ := shortcut_of_mem (k := k) n hs'
      exact .short _ _ hdel h5 (tame_of_ok hX n s' (h6 hs) h4)

/-! ### Strategies -/

/-- All orders of a list. The first argument bounds the length. -/
def orders : ℕ → MWord → List MWord
  | 0, _ => [[]]
  | n + 1, l => if l = [] then [[]] else l.flatMap fun x => (orders n (l.erase x)).map (x :: ·)

theorem mem_orders : ∀ (n : ℕ) (l s : MWord), l.length ≤ n → s.Perm l → s ∈ orders n l
  | 0, l, s, hn, h => by
    have : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    subst this; rw [List.perm_nil.1 h]; exact List.mem_singleton.2 rfl
  | n + 1, l, s, hn, h => by
    unfold orders
    split_ifs with h0
    · subst h0; rw [List.perm_nil.1 h]; exact List.mem_singleton.2 rfl
    · rcases s with _ | ⟨x, s⟩
      · exact absurd (List.nil_perm.1 h) h0
      · have hx : x ∈ l := h.subset List.mem_cons_self
        refine List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨s, mem_orders n _ s ?_ ?_, rfl⟩⟩
        · rw [List.length_erase_of_mem hx]; omega
        · exact (List.cons_perm_iff_perm_erase.1 h).2

/-- All sublists. -/
def subs : MWord → List MWord
  | [] => [[]]
  | x :: l => subs l ++ (subs l).map (x :: ·)

theorem mem_subs : ∀ {l s : MWord}, s.Sublist l → s ∈ subs l
  | _, _, .slnil => List.mem_singleton.2 rfl
  | _, _, .cons _ h => List.mem_append_left _ (mem_subs h)
  | _, _, .cons_cons _ h => List.mem_append_right _ (List.mem_map.2 ⟨_, mem_subs h, rfl⟩)

/-- The words that use the passes `l`, with the pass `x` first if it occurs, stay in the family after the
exchange or have a tame shortcut. -/
noncomputable def passesOk (T X n : ℕ) (x : ℕ × ℕ) (l : MWord) : Bool :=
  allB (fun A => sel (bit T (exMask X A)) true
    (allB (fun s => anyB (tameB T X n) (shorts n s))
      (if x ∈ A then (orders n (A.erase x)).map (x :: ·) else orders n A))) (subs l)

/-- At `X` the exits `φ[i]`, listed in the order of the entries, serve for words that start with the entry
number `i`. -/
noncomputable def strategyOk (k T X n : ℕ) (Φ : List (List ℕ)) : Bool :=
  force (elems k X |>.length) fun m => sel (m.ble n) (sel ((Φ.length).beq m)
    (allB (fun i => (fun φ => sel (sel (φ.length.beq m) (decide φ.Nodup) false)
      (sel (allB (fun q => sel (q.blt k) (!bit X q) false) φ)
        (passesOk T X n ((elems k X).getD i 0, φ.getD i 0) ((elems k X).zip φ)) false) false) (Φ.getD i []))
      (List.range m)) false) false

theorem elems_eq (k S : ℕ) : elems k S = (List.range k).filter fun i => S.testBit i := by
  unfold elems
  generalize List.range k = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [Masks.fold_cons, ih, sel_eq, bit_eq, List.filter_cons]

theorem mem_elems {k S i : ℕ} : i ∈ elems k S ↔ i < k ∧ S.testBit i = true := by
  rw [elems_eq, List.mem_filter, List.mem_range]

theorem exMask_perm {X : ℕ} {s s' : MWord} (h : s.Perm s') : exMask X s = exMask X s' := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Bool.eq_iff_iff, testBit_exMask, testBit_exMask]
  simp only [h.mem_iff]

theorem passes_tame {T X n : ℕ} (hX : X < 2 ^ k) {x : ℕ × ℕ} {l : MWord} (hl : Small k l)
    (hlen : l.length ≤ n) (h : passesOk T X n x l = true) :
    ∀ (m : ℕ) (s : MWord), s.length = m → s.Nodup → s ⊆ l → (x ∉ s ∨ ∃ t, s = x :: t) →
      Tame (famT k T) (mset (lab k) k X) (toWord k s) := by
  intro m
  induction m with
  | zero =>
    intro s h0 _ _ _
    rw [List.length_eq_zero_iff.1 h0]
    -- the empty word
    have h1 := allB_iff.1 h [] (mem_subs (List.nil_sublist l))
    rw [sel_eq] at h1
    split_ifs at h1 with h2
    · exact .good _ (fun u x v e => by simp [toWord] at e) (exch_mem_famT hX (fun x hx => absurd hx List.not_mem_nil) h2)
    · exact absurd ‹x ∈ []› List.not_mem_nil
    · obtain ⟨s', hs', _⟩ := anyB_iff.1 (allB_iff.1 h1 [] (mem_orders n [] [] (Nat.zero_le _) (List.Perm.refl _)))
      rcases n with _ | n
      · exact absurd hs' List.not_mem_nil
      · simp [shorts, jumps] at hs'
  | succ m ih =>
    intro s h0 hs hsl hx
    have hsmall : Small k s := fun y hy => hl y (hsl hy)
    obtain ⟨A, hAs, hAl⟩ := List.subperm_of_subset hs hsl
    have h1 := allB_iff.1 h A (mem_subs hAl)
    have hdel : ∀ u y v, toWord k s = u ++ y :: v → Tame (famT k T) (mset (lab k) k X) (u ++ v) := by
      intro u y v e
      obtain ⟨u', w, h1, h2, h3⟩ := List.map_eq_append_iff.1 e
      obtain ⟨y', v', h4, h5, h6⟩ := List.map_eq_cons_iff.1 h3
      subst h4
      have := ih (u' ++ v') (by rw [h1] at h0; simp only [List.length_append, List.length_cons] at h0 ⊢; omega)
        (by rw [h1] at hs; exact hs.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _))
        (fun z hz => hsl (by
          rw [h1]; rcases List.mem_append.1 hz with hz | hz
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
        (by
          rcases hx with hx | ⟨t, rfl⟩
          · left; intro hz; apply hx
            rw [h1]; rcases List.mem_append.1 hz with hz | hz
            · exact List.mem_append_left _ hz
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)
          · rcases u' with _ | ⟨u₀, u'⟩
            · left
              simp only [List.nil_append, List.cons.injEq] at h1
              rw [List.nil_append, ← h1.2]; exact (List.nodup_cons.1 hs).1
            · right
              simp only [List.cons_append, List.cons.injEq] at h1
              rw [← h1.1]; exact ⟨u' ++ v', rfl⟩)
      rw [← h2, ← h6]; unfold toWord at this; rwa [List.map_append] at this
    rw [sel_eq, exMask_perm hAs] at h1
    split_ifs at h1 with h2 h3
    · exact .good _ hdel (exch_mem_famT hX hsmall h2)
    · obtain ⟨t, rfl⟩ : ∃ t, s = x :: t := hx.resolve_left fun h => h (hAs.mem_iff.1 h3)
      have h4 : x :: t ∈ (orders n (A.erase x)).map (x :: ·) :=
        List.mem_map.2 ⟨t, mem_orders n _ t (by
          rw [List.length_erase_of_mem h3]; have := hAl.length_le; omega) (List.cons_perm_iff_perm_erase.1 hAs.symm).2, rfl⟩
      obtain ⟨s', hs', h5⟩ := anyB_iff.1 (allB_iff.1 h1 _ h4)
      obtain ⟨h6, h7⟩ := shortcut_of_mem (k := k) n hs'
      exact .short _ _ hdel h6 (tame_of_ok hX n s' (h7 hsmall) h5)
    · have h4 : s ∈ orders n A := mem_orders n _ s (hAl.length_le.trans hlen) hAs.symm
      obtain ⟨s', hs', h5⟩ := anyB_iff.1 (allB_iff.1 h1 _ h4)
      obtain ⟨h6, h7⟩ := shortcut_of_mem (k := k) n hs'
      exact .short _ _ hdel h6 (tame_of_ok hX n s' (h7 hsmall) h5)

theorem extendable_of_ok {T X n : ℕ} (hX : X < 2 ^ k) (hXT : T.testBit X = true) {Φ : List (List ℕ)}
    (h : strategyOk k T X n Φ = true) : Extendable univ (famT k T) (mset (lab k) k X) [] := by
  unfold strategyOk at h
  rw [force_eq, and_sel, and_sel] at h
  obtain ⟨h1, _, h3⟩ := h
  have hE : (elems k X).Nodup := by rw [elems_eq]; exact List.nodup_range.filter _
  have hn : (elems k X).length ≤ n := Nat.le_of_ble_eq_true h1
  -- the list of passes for the first entry number `i`
  let l : ℕ → MWord := fun i => (elems k X).zip (Φ.getD i [])
  have prop : ∀ i < (elems k X).length, (Φ.getD i []).length = (elems k X).length ∧ (Φ.getD i []).Nodup ∧
      (∀ q ∈ Φ.getD i [], q < k ∧ X.testBit q = false) ∧
      passesOk T X n ((elems k X).getD i 0, (Φ.getD i []).getD i 0) (l i) = true := by
    intro i hi
    have h4 := allB_iff.1 h3 i (List.mem_range.2 hi)
    rw [and_sel, and_sel, and_sel] at h4
    refine ⟨Nat.eq_of_beq_eq_true h4.1.1, of_decide_eq_true h4.1.2, fun q hq => ?_, h4.2.2⟩
    have := allB_iff.1 h4.2.1 q hq
    rw [and_sel, bit_eq] at this
    exact ⟨lt_of_blt this.1, by simpa using this.2⟩
  have hl1 : ∀ i < (elems k X).length, (l i).map Prod.fst = elems k X := fun i hi =>
    List.map_fst_zip (le_of_eq (prop i hi).1.symm)
  have hl2 : ∀ i < (elems k X).length, (l i).map Prod.snd = Φ.getD i [] := fun i hi =>
    List.map_snd_zip (le_of_eq (prop i hi).1)
  have hlnd : ∀ i < (elems k X).length, (l i).Nodup := fun i hi =>
    List.Nodup.of_map Prod.fst (by rw [hl1 i hi]; exact hE)
  have hlsmall : ∀ i < (elems k X).length, Small k (l i) := fun i hi x hx => by
    refine ⟨(mem_elems.1 (hl1 i hi ▸ List.mem_map_of_mem hx)).1, ?_⟩
    exact ((prop i hi).2.2.1 x.2 (hl2 i hi ▸ List.mem_map_of_mem hx)).1
  let x : ℕ → ℕ × ℕ := fun i => ((elems k X).getD i 0, (Φ.getD i []).getD i 0)
  have hxl : ∀ i < (elems k X).length, x i ∈ l i := fun i hi => by
    refine List.mem_iff_getElem.2 ⟨i, by simp only [l, List.length_zip, (prop i hi).1]; omega, ?_⟩
    have hd : ∀ (L : List ℕ) (h : i < L.length), L[i] = L.getD i 0 := fun L h => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
    simp only [l, x, List.getElem_zip]
    exact Prod.ext (hd _ _) (hd _ _)
  have fst_inj : ∀ i < (elems k X).length, ∀ y ∈ l i, ∀ z ∈ l i, y.1 = z.1 → y = z := fun i hi y hy z hz h =>
    List.inj_on_of_nodup_map (by rw [hl1 i hi]; exact hE) hy hz h
  have snd_inj : ∀ i < (elems k X).length, ∀ y ∈ l i, ∀ z ∈ l i, y.2 = z.2 → y = z := fun i hi y hy z hz h =>
    List.inj_on_of_nodup_map (by rw [hl2 i hi]; exact (prop i hi).2.1) hy hz h
  have entry : ∀ i < (elems k X).length, ∀ p < k, X.testBit p = true → ∃ y ∈ l i, y.1 = p := fun i hi p hp hXp => by
    have : p ∈ (l i).map Prod.fst := by rw [hl1 i hi]; exact mem_elems.2 ⟨hp, hXp⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this; exact ⟨y, hy, e⟩
  have mem := fun {X i : ℕ} (hi : i < k) => (labels_lab k).mem_mset_apply (X := X) hi
  have hinj := (labels_lab k).inj
  -- words that follow the strategy
  let G : Word (Fin k) → Prop := fun w => w = [] ∨ ∃ i < (elems k X).length, ∃ s : MWord, w = toWord k s ∧ s.Nodup ∧
    s ⊆ l i ∧ ∃ t, s = x i :: t
  refine extendable_of_strategy G ?_ ?_ ?_ [] (.inl rfl)
  · rintro w (rfl | ⟨i, hi, s, rfl, hs, hsl, ht⟩)
    · refine .good _ (fun u x v e => by simp at e) ⟨X, hX, hXT, ?_⟩
      simp [exch]
    · exact passes_tame hX (hlsmall i hi) (by
        simp only [l, List.length_zip, (prop i hi).1]; omega) (prop i hi).2.2.2 _ s rfl hs hsl (.inr ht)
  · rintro w (rfl | ⟨i, hi, s, rfl, hs, hsl, _⟩)
    · simp
    · rw [fst_toWord]
      have h5 : (s.map Prod.fst).Nodup := hs.map_on fun y hy z hz h => fst_inj i hi y (hsl hy) z (hsl hz) h
      have h6 : ∀ p ∈ s.map Prod.fst, p < k ∧ X.testBit p = true := fun p hp => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
        exact mem_elems.1 (hl1 i hi ▸ List.mem_map_of_mem (hsl hy))
      refine ⟨h5.map_on fun p hp q hq h => hinj (h6 p hp).1 (h6 q hq).1 h, fun p hp => ?_⟩
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      exact (mem (h6 p' hp').1).2 (h6 p' hp').2
  · intro w hw p hp hpw
    obtain ⟨p', hp', hXp, rfl⟩ := mem_mset.1 hp
    -- the exit given by the strategy
    have go : ∀ i < (elems k X).length, ∀ s : MWord, s.Nodup → s ⊆ l i → w = toWord k s →
        (s = [] → x i = ((elems k X).getD i 0, (Φ.getD i []).getD i 0) ∧ (x i).1 = p') → (s ≠ [] → ∃ t, s = x i :: t) →
        ∃ q ∈ univ \ mset (lab k) k X, q ∉ w.map Prod.snd ∧ G (w ++ [(lab k p', q)]) := by
      rintro i hi s hs hsl rfl h7 h8
      obtain ⟨y, hy, rfl⟩ := entry i hi p' hp' hXp
      have hy2 := (prop i hi).2.2.1 y.2 (hl2 i hi ▸ List.mem_map_of_mem hy)
      have hys : y ∉ s := fun h => hpw (by rw [fst_toWord]; exact List.mem_map_of_mem (List.mem_map_of_mem h))
      refine ⟨lab k y.2, ?_, ?_, .inr ⟨i, hi, s ++ [y], ?_, ?_, ?_, ?_⟩⟩
      · rw [mem_sdiff, mem hy2.1, hy2.2]; simp
      · rw [snd_toWord]
        intro h
        obtain ⟨q, hq, h9⟩ := List.mem_map.1 h
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
        have := hinj (hlsmall i hi z (hsl hz)).2 hy2.1 h9
        exact hys (snd_inj i hi z (hsl hz) y hy this ▸ hz)
      · simp [toWord, Prod.map]
      · exact List.nodup_append.2 ⟨hs, List.nodup_singleton _, fun a ha b hb => by
          rw [List.mem_singleton.1 hb]; exact fun h => hys (h ▸ ha)⟩
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hsl hz
        · rw [List.mem_singleton.1 hz]; exact hy
      · by_cases h9 : s = []
        · subst h9
          exact ⟨[], by rw [List.nil_append, fst_inj i hi y hy (x i) (hxl i hi) (h7 rfl).2.symm]⟩
        · obtain ⟨t, rfl⟩ := h8 h9
          exact ⟨t ++ [y], rfl⟩
    rcases hw with rfl | ⟨i, hi, s, rfl, hs, hsl, t, rfl⟩
    · -- the first entry
      obtain ⟨i, hi, h9⟩ := List.mem_iff_getElem.1 (mem_elems.2 ⟨hp', hXp⟩)
      refine go i hi [] List.nodup_nil (List.nil_subset _) rfl (fun _ => ⟨rfl, ?_⟩) (fun h => absurd rfl h)
      simp only [x]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact h9
    · exact go i hi _ hs hsl rfl (fun h => by cases h) (fun _ => ⟨t, rfl⟩)

/-- The masks in `C`, with a strategy for each, form a rerouting system. -/
noncomputable def reroutingOk (k n : ℕ) (C : List (ℕ × List (List ℕ))) : Bool :=
  force (union (C.map Prod.fst)) fun T => sel (T.beq 0) false
    (allB (fun c => sel (sel (c.1.blt (2 ^ k)) (bit T (full k ^^^ c.1)) false) (strategyOk k T c.1 n c.2) false) C)

theorem isRerouting_of_ok {n : ℕ} {C : List (ℕ × List (List ℕ))} (h : reroutingOk k n C = true) :
    IsRerouting univ {Y : Finset (Fin k) | ∃ X ∈ C.map Prod.fst, X < 2 ^ k ∧ Y = mset (lab k) k X} := by
  unfold reroutingOk at h
  rw [force_eq, sel_eq] at h
  split_ifs at h with h0
  have h1 := allB_iff.1 h
  have e1 : famT k (union (C.map Prod.fst)) = {Y | ∃ X ∈ C.map Prod.fst, X < 2 ^ k ∧ Y = mset (lab k) k X} := by
    ext Y
    simp only [famT, Set.mem_ofPred_eq, testBit_union]
    exact ⟨fun ⟨X, h2, h3, h4⟩ => ⟨X, h3, h2, h4⟩, fun ⟨X, h2, h3, h4⟩ => ⟨X, h3, h2, h4⟩⟩
  rw [← e1]
  have h2 : ∀ X, (union (C.map Prod.fst)).testBit X = true → X < 2 ^ k ∧ ∃ Φ, strategyOk k (union (C.map Prod.fst)) X n Φ = true ∧
      (union (C.map Prod.fst)).testBit (full k ^^^ X) = true := by
    intro X hX
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((testBit_union _ _).1 hX)
    have := h1 c hc
    rw [and_sel, and_sel, bit_eq] at this
    exact ⟨lt_of_blt this.1.1, c.2, this.2, this.1.2⟩
  refine ⟨?_, fun X _ => subset_univ X, ?_, ?_⟩
  · obtain ⟨c, hc⟩ : ∃ c, c ∈ C := by
      rcases C with _ | ⟨c, C⟩
      · exact absurd rfl h0
      · exact ⟨c, List.mem_cons_self⟩
    have h3 : (union (C.map Prod.fst)).testBit c.1 = true := (testBit_union _ _).2 (List.mem_map_of_mem hc)
    exact ⟨_, c.1, (h2 _ h3).1, h3, rfl⟩
  · rintro _ ⟨X, hX, hXT, rfl⟩
    obtain ⟨_, _, _, h3⟩ := h2 X hXT
    exact ⟨_, full_xor_lt hX, h3, (mset_compl X).symm⟩
  · rintro _ ⟨X, hX, hXT, rfl⟩
    obtain ⟨_, Φ, h3, _⟩ := h2 X hXT
    exact extendable_of_ok hX hXT h3

end

end Trailcore
