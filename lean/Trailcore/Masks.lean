import Trailcore.Sat
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Data.Finset.Sort

/-!
# Families of sets as bit masks

A set of elements `0, …, m - 1` is represented by a number, and a family of sets by a predicate on
numbers. This file contains the clause generators for refutations about base families: basis exchange,
irreducibility, forbidden patterns, single facts and symmetry breaking, with their soundness.
-/

namespace Trailcore.Masks

open Trailcore.Sat

/-- Fold over a list, by the recursor. -/
noncomputable def fold {α β : Type} (f : α → β → β) (b : β) (l : List α) : β := List.rec b (fun a _ r => f a r) l

@[simp] theorem fold_nil {α β : Type} (f : α → β → β) (b : β) : fold f b [] = b := rfl
@[simp] theorem fold_cons {α β : Type} (f : α → β → β) (b : β) (a : α) (l : List α) :
    fold f b (a :: l) = f a (fold f b l) := rfl

/-- `if b then x else y`, by the recursor. -/
@[reducible] def sel {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b

theorem sel_eq {α : Type} (b : Bool) (x y : α) : sel b x y = if b then x else y := by cases b <;> rfl

/-- The bit `i` of `x`. -/
def bit (x i : ℕ) : Bool := ((x >>> i) &&& 1).beq 1

theorem bit_eq (x i : ℕ) : bit x i = x.testBit i := by
  unfold bit Nat.testBit
  rw [Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> i) with h | h <;> rw [h] <;> rfl

theorem lt_of_blt {a b : ℕ} (h : a.blt b = true) : a < b := Nat.le_of_ble_eq_true h

theorem testBit_shiftLeft_one (i j : ℕ) : (1 <<< i).testBit j = decide (i = j) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The union of the singletons `1 <<< f a` over the members of a list that satisfy a test. -/
theorem testBit_fold {α : Type} (f : α → ℕ) (c : α → Bool) (l : List α) (j : ℕ) :
    (fold (fun a r => sel (c a) (r ||| (1 <<< f a)) r) 0 l).testBit j = true ↔ ∃ a ∈ l, c a = true ∧ f a = j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [fold_cons, sel_eq]
    by_cases h : c a = true
    · rw [ite_eq_left h, Nat.testBit_or, Bool.or_eq_true, ih, testBit_shiftLeft_one, decide_eq_true_eq]
      constructor
      · rintro (⟨b, h1, h2⟩ | h1)
        · exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩
        · exact ⟨a, List.mem_cons_self, h, h1⟩
      · rintro ⟨b, h1, h2, h3⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact .inr h3
        · exact .inl ⟨b, h1, h2, h3⟩
    · rw [ite_eq_right h, ih]
      constructor
      · rintro ⟨b, h1, h2⟩; exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨b, h1, h2, h3⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd h2 h
        · exact ⟨b, h1, h2, h3⟩

/-! ### Basis exchange -/

/-- `φ` has the exchange property for sets of elements below `m`. -/
def Exchange (m : ℕ) (φ : ℕ → Prop) : Prop :=
  ∀ A B a, a < m → A.testBit a = true → B.testBit a = false → φ A → φ B →
    ∃ b < m, B.testBit b = true ∧ A.testBit b = false ∧ φ ((A ^^^ (1 <<< a)) ||| (1 <<< b))

/-- The clause "if `A` and `B` are bases, some `A - a + b` with `b ∈ B \ A` is a basis". -/
noncomputable def exGen (m A B a : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  k (fold (fun b r => sel (sel (bit B b) (!bit A b) false) (r ||| (1 <<< ((A ^^^ (1 <<< a)) ||| (1 <<< b)))) r) 0
    (List.range m)) ((1 <<< A) ||| (1 <<< B))

/-- Validity of the description `A`, `B`, `a`. -/
def exOk (m A B a : ℕ) : Bool := sel (bit A a) (sel (bit B a) false (a.blt m)) false

theorem exGen_holds {m : ℕ} {φ : ℕ → Prop} (h : Exchange m φ) {A B a : ℕ} (hok : exOk m A B a = true) :
    GenHolds φ (exGen m A B a) := by
  refine ⟨_, _, fun f => rfl, ?_⟩
  unfold exOk at hok
  rw [bit_eq, bit_eq] at hok
  cases h1 : A.testBit a <;> rw [h1] at hok <;> dsimp only [sel] at hok
  · cases hok
  cases h2 : B.testBit a <;> rw [h2] at hok <;> dsimp only [sel] at hok
  swap
  · cases hok
  have h3 : a < m := lt_of_blt hok
  by_cases hA : φ A
  · by_cases hB : φ B
    · obtain ⟨b, hb, hb1, hb2, hb3⟩ := h A B a h3 h1 h2 hA hB
      refine .inl ⟨_, (testBit_fold (fun b => (A ^^^ (1 <<< a)) ||| (1 <<< b))
        (fun b => sel (bit B b) (!bit A b) false) _ _).2 ⟨b, List.mem_range.2 hb, ?_, rfl⟩, hb3⟩
      rw [bit_eq, bit_eq, hb1, hb2]; rfl
    · exact .inr ⟨B, by rw [Nat.testBit_or, testBit_shiftLeft_one B B]; simp, hB⟩
  · exact .inr ⟨A, by rw [Nat.testBit_or, testBit_shiftLeft_one A A]; simp, hA⟩

/-! ### Pairings -/

/-- The partner of `i` in a list `[a₁, b₁, a₂, b₂, …]` of pairs. -/
def partner : List ℕ → ℕ → ℕ
  | a :: b :: l, i => if i = a then b else if i = b then a else partner l i
  | _, i => i

theorem partner_mem : ∀ (l : List ℕ), ∀ i ∈ l, partner l i ∈ l
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: l, i, hi => by
    unfold partner
    split_ifs with h5 h6
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (partner_mem l i ?_))
      rcases List.mem_cons.1 hi with h | h
      · exact absurd h h5
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h h6
        · exact h

/-- The list is a perfect matching of the elements below `m`. -/
def IsPairing (m : ℕ) (l : List ℕ) : Prop := ∀ i < m, partner l i < m ∧ partner l (partner l i) = i ∧ partner l i ≠ i

/-- `X` contains one element of every pair and nothing else. -/
def IsTransversal (m : ℕ) (l : List ℕ) (X : ℕ) : Prop :=
  (∀ i, X.testBit i = true → i < m) ∧ ∀ i < m, (X.testBit i = true ↔ X.testBit (partner l i) = false)

/-- All transversals of a list of pairs. -/
noncomputable def transversals : List ℕ → List ℕ
  | a :: b :: l => fold (fun x r => (x ||| (1 <<< a)) :: (x ||| (1 <<< b)) :: r) [] (transversals l)
  | _ => [0]

theorem mem_transversals_cons {a b : ℕ} {l : List ℕ} {X : ℕ} : X ∈ transversals (a :: b :: l) ↔
    ∃ x ∈ transversals l, X = x ||| (1 <<< a) ∨ X = x ||| (1 <<< b) := by
  have h : ∀ L : List ℕ, X ∈ fold (fun x r => (x ||| (1 <<< a)) :: (x ||| (1 <<< b)) :: r) [] L ↔
      ∃ x ∈ L, X = x ||| (1 <<< a) ∨ X = x ||| (1 <<< b) := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [fold_cons, List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨y, h1, h2⟩)
        · exact ⟨x, List.mem_cons_self, .inl h⟩
        · exact ⟨x, List.mem_cons_self, .inr h⟩
        · exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨y, h1, h2⟩
        rcases List.mem_cons.1 h1 with rfl | h1
        · rcases h2 with h2 | h2
          · exact .inl h2
          · exact .inr (.inl h2)
        · exact .inr (.inr ⟨y, h1, h2⟩)
  exact h _

/-- Every set that contains one element of each pair of a list without repetitions and nothing else is in
the list of transversals. -/
theorem mem_transversals : ∀ (l : List ℕ) (X : ℕ), l.Nodup → l.length % 2 = 0 →
    (∀ i, X.testBit i = true → i ∈ l) → (∀ i ∈ l, (X.testBit i = true ↔ X.testBit (partner l i) = false)) →
    X ∈ transversals l
  | [], X, _, _, h, _ => by
    have : X = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.zero_testBit]
      cases hi : X.testBit i
      · rfl
      · exact absurd (h i hi) List.not_mem_nil
    rw [this]; exact List.mem_singleton.2 rfl
  | [a], _, _, h, _, _ => by simp at h
  | a :: b :: l, X, hnd, hlen, hsub, hX => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h2
    have hab : a ≠ b := fun h => h1 (h ▸ List.mem_cons_self)
    have pa : partner (a :: b :: l) a = b := by simp [partner]
    have pb : partner (a :: b :: l) b = a := by simp [partner, hab.symm]
    have pl : ∀ i, i ≠ a → i ≠ b → partner (a :: b :: l) i = partner l i := fun i h5 h6 => by
      simp [partner, h5, h6]
    -- the element of the first pair that is in `X`
    have key : ∀ c d : ℕ, X.testBit c = true → X.testBit d = false → ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) →
        ∃ x ∈ transversals l, X = x ||| (1 <<< c) := by
      intro c d hc hd hcd
      have hbit : ∀ i, (X ^^^ (1 <<< c)).testBit i = true ↔ X.testBit i = true ∧ i ≠ c := by
        intro i
        rw [Nat.testBit_xor, testBit_shiftLeft_one]
        by_cases h : c = i
        · subst h; simp [hc]
        · simp [h, Ne.symm h]
      have hout : ∀ i, i ∈ l → i ≠ a ∧ i ≠ b := fun i hi =>
        ⟨fun h => h1 (h ▸ List.mem_cons_of_mem _ hi), fun h => h3 (h ▸ hi)⟩
      have hpl : ∀ i ∈ l, partner l i ∈ l := partner_mem l
      refine ⟨X ^^^ (1 <<< c), mem_transversals l _ h4 (by simp only [List.length_cons] at hlen; omega) ?_ ?_, ?_⟩
      · intro i hi
        obtain ⟨h5, h6⟩ := (hbit i).1 hi
        have h7 : i ≠ d := fun h => by rw [h, hd] at h5; cases h5
        have h8 := hsub i h5
        rcases List.mem_cons.1 h8 with h | h
        · rcases hcd with ⟨h9, h10⟩ | ⟨h9, h10⟩
          · exact absurd (h.trans h9.symm) h6
          · exact absurd (h.trans h10.symm) h7
        · rcases List.mem_cons.1 h with h | h
          · rcases hcd with ⟨h9, h10⟩ | ⟨h9, h10⟩
            · exact absurd (h.trans h10.symm) h7
            · exact absurd (h.trans h9.symm) h6
          · exact h
      · intro i hi
        obtain ⟨h5, h6⟩ := hout i hi
        obtain ⟨h7, h8⟩ := hout _ (hpl i hi)
        have h9 := hX i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
        rw [pl i h5 h6] at h9
        have hc' : ∀ j, j ≠ a → j ≠ b → j ≠ c := by rcases hcd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> intro j h h' <;> assumption
        have e1 : (X ^^^ (1 <<< c)).testBit i = X.testBit i := by
          rw [Bool.eq_iff_iff, hbit]; exact and_iff_left (hc' i h5 h6)
        have e2 : (X ^^^ (1 <<< c)).testBit (partner l i) = X.testBit (partner l i) := by
          rw [Bool.eq_iff_iff, hbit]; exact and_iff_left (hc' _ h7 h8)
        rw [e1, e2]; exact h9
      · apply Nat.eq_of_testBit_eq; intro i
        rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, hbit, testBit_shiftLeft_one, decide_eq_true_eq]
        constructor
        · intro h; by_cases h5 : c = i
          · exact .inr h5
          · exact .inl ⟨h, Ne.symm h5⟩
        · rintro (h | rfl)
          · exact h.1
          · exact hc
    have h5 := hX a List.mem_cons_self
    rw [pa] at h5
    rw [mem_transversals_cons]
    cases ha : X.testBit a
    · have hb : X.testBit b = true := by
        cases hb : X.testBit b
        · rw [ha, hb] at h5; exact absurd (h5.2 rfl) (by simp)
        · rfl
      obtain ⟨x, hx, e⟩ := key b a hb ha (.inr ⟨rfl, rfl⟩)
      exact ⟨x, hx, .inr e⟩
    · obtain ⟨x, hx, e⟩ := key a b ha (h5.1 ha) (.inl ⟨rfl, rfl⟩)
      exact ⟨x, hx, .inl e⟩

theorem testBit_full {m i : ℕ} : ((1 <<< m) - 1).testBit i = decide (i < m) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

/-- The set of the entries of a list. -/
noncomputable def union (l : List ℕ) : ℕ := fold (fun a r => r ||| (1 <<< a)) 0 l

theorem testBit_union (l : List ℕ) (i : ℕ) : (union l).testBit i = true ↔ i ∈ l := by
  have := testBit_fold (fun a : ℕ => a) (fun _ => true) l i
  simpa [union, sel_eq] using this

/-- The entries of the list are the numbers below `m`, each once. -/
noncomputable def permOk (m : ℕ) (l : List ℕ) : Bool := sel (l.length.beq m) ((union l).beq ((1 <<< m) - 1)) false

theorem permOk_iff {m : ℕ} {l : List ℕ} (h : permOk m l = true) :
    l.length = m ∧ l.Nodup ∧ ∀ i, i ∈ l ↔ i < m := by
  unfold permOk at h
  cases h1 : l.length.beq m <;> rw [h1] at h <;> dsimp only [sel] at h
  · cases h
  have h2 := Nat.eq_of_beq_eq_true h1
  have h3 := Nat.eq_of_beq_eq_true h
  have h4 : ∀ i, i ∈ l ↔ i < m := fun i => by
    rw [← testBit_union, h3, testBit_full, decide_eq_true_eq]
  refine ⟨h2, ?_, h4⟩
  have h5 : l.toFinset = Finset.range m := by ext i; rw [List.mem_toFinset, h4, Finset.mem_range]
  have h6 : l.dedup.length = l.length := by rw [← List.card_toFinset, h5, Finset.card_range, h2]
  rw [← List.dedup_eq_self]
  exact (List.dedup_sublist l).eq_of_length h6

/-- No pairing has all its transversals in the family. -/
def Irreducible (m : ℕ) (φ : ℕ → Prop) : Prop :=
  ∀ l, permOk m l = true → m % 2 = 0 → ∃ X ∈ transversals l, ¬ φ X

/-- The clause "some transversal of the pairing is not in the family". -/
noncomputable def pairGen (l : List ℕ) (k : ℕ → ℕ → Bool) : Bool := k 0 (union (transversals l))

theorem pairGen_holds {m : ℕ} {φ : ℕ → Prop} (h : Irreducible m φ) (hm : m % 2 = 0) {l : List ℕ}
    (hl : permOk m l = true) : GenHolds φ (pairGen l) := by
  refine ⟨_, _, fun f => rfl, ?_⟩
  obtain ⟨X, hX, hX'⟩ := h l hl hm
  exact .inr ⟨X, (testBit_union _ _).2 hX, hX'⟩

/-! ### Images and patterns -/

/-- The image of a set under the map given by a list of values. -/
noncomputable def img (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ r X => sel (bit X 0) (r (X >>> 1) ||| (1 <<< a)) (r (X >>> 1))) l

theorem testBit_img : ∀ (l : List ℕ) (X j : ℕ),
    (img l X).testBit j = true ↔ ∃ i, X.testBit i = true ∧ l[i]? = some j
  | [], X, j => by
    change (0 : ℕ).testBit j = true ↔ _
    simp
  | a :: l, X, j => by
    change (sel (bit X 0) (img l (X >>> 1) ||| (1 <<< a)) (img l (X >>> 1))).testBit j = true ↔ _
    have ih := testBit_img l (X >>> 1) j
    have h1 : (∃ i, X.testBit i = true ∧ (a :: l)[i]? = some j) ↔
        (X.testBit 0 = true ∧ a = j) ∨ ∃ i, X.testBit (i + 1) = true ∧ l[i]? = some j := by
      constructor
      · rintro ⟨_ | i, h1, h2⟩
        · exact .inl ⟨h1, by simpa using h2⟩
        · exact .inr ⟨i, h1, by simpa using h2⟩
      · rintro (⟨h1, h2⟩ | ⟨i, h1, h2⟩)
        · exact ⟨0, h1, by simpa using h2⟩
        · exact ⟨i + 1, h1, by simpa using h2⟩
    have h2 : ∀ i, (X >>> 1).testBit i = X.testBit (i + 1) := fun i => by
      rw [Nat.testBit_shiftRight, Nat.add_comm]
    simp only [h2] at ih
    rw [h1, sel_eq, bit_eq]
    by_cases h : X.testBit 0 = true
    · rw [ite_eq_left h, Nat.testBit_or, Bool.or_eq_true, ih, testBit_shiftLeft_one, decide_eq_true_eq]
      simp only [h, true_and]; exact or_comm
    · rw [ite_eq_right h, ih]; simp [h]

/-- A pattern: a number of elements, the sets that must be in the family and those that must not. -/
structure Pattern where
  /-- number of elements -/
  size : ℕ
  /-- sets in the family -/
  ins : List ℕ
  /-- sets not in the family -/
  outs : List ℕ

/-- The entries of `l` are different, below `m` and not in `C`. -/
noncomputable def placeOk (m k C : ℕ) (l : List ℕ) : Bool :=
  sel (l.length.beq k) (sel (l.all fun a => a.blt m) (sel (decide (l.Nodup)) ((union l &&& C).beq 0) false) false) false

/-- The pattern does not occur in the family, not even after adding a fixed set `C` to all sets. -/
def Avoids (m : ℕ) (φ : ℕ → Prop) (P : Pattern) : Prop := ∀ C l, placeOk m P.size C l = true → C < 2 ^ m →
  ¬ ((∀ X ∈ P.ins, φ (img l X ||| C)) ∧ ∀ X ∈ P.outs, ¬ φ (img l X ||| C))

/-- The clause that excludes one occurrence of a pattern. -/
noncomputable def patGen (P : Pattern) (C : ℕ) (l : List ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  k (fold (fun X r => r ||| (1 <<< (img l X ||| C))) 0 P.outs) (fold (fun X r => r ||| (1 <<< (img l X ||| C))) 0 P.ins)

theorem testBit_fold' {α : Type} (f : α → ℕ) (l : List α) (j : ℕ) :
    (fold (fun a r => r ||| (1 <<< f a)) 0 l).testBit j = true ↔ ∃ a ∈ l, f a = j := by
  have := testBit_fold f (fun _ => true) l j
  simpa [sel_eq] using this

theorem patGen_holds {m : ℕ} {φ : ℕ → Prop} {P : Pattern} (h : Avoids m φ P) {C : ℕ} {l : List ℕ}
    (hl : placeOk m P.size C l = true) (hC : C < 2 ^ m) : GenHolds φ (patGen P C l) := by
  refine ⟨_, _, fun f => rfl, ?_⟩
  have h1 := h C l hl hC
  rw [not_and_or] at h1
  push Not at h1
  rcases h1 with ⟨X, hX, hX'⟩ | ⟨X, hX, hX'⟩
  · exact .inr ⟨_, (testBit_fold' _ _ _).2 ⟨X, hX, rfl⟩, hX'⟩
  · exact .inl ⟨_, (testBit_fold' _ _ _).2 ⟨X, hX, rfl⟩, hX'⟩

/-! ### Facts -/

/-- The clause "`X` is in the family". -/
def factGen (X : ℕ) (k : ℕ → ℕ → Bool) : Bool := k (1 <<< X) 0

theorem factGen_holds {φ : ℕ → Prop} {X : ℕ} (h : φ X) : GenHolds φ (factGen X) :=
  ⟨_, _, fun f => rfl, .inl ⟨X, by rw [testBit_shiftLeft_one]; simp, h⟩⟩

/-- The clause "`X` is not in the family". -/
def nonGen (X : ℕ) (k : ℕ → ℕ → Bool) : Bool := k 0 (1 <<< X)

theorem nonGen_holds {φ : ℕ → Prop} {X : ℕ} (h : ¬ φ X) : GenHolds φ (nonGen X) :=
  ⟨_, _, fun f => rfl, .inr ⟨X, by rw [testBit_shiftLeft_one]; simp, h⟩⟩

/-! ### Symmetry breaking -/

/-- `v` is larger than `u` in the lexicographic order for the order `ord` of the sets. -/
def LexLt : List ℕ → (ℕ → Prop) → (ℕ → Prop) → Prop
  | [], _, _ => False
  | x :: xs, u, v => (¬ u x ∧ v x) ∨ ((u x ↔ v x) ∧ LexLt xs u v)

/-- The family is not smaller than its image under any permutation accepted by `sym`. -/
def LexMax (ord : List ℕ) (sym : List ℕ → Bool) (φ : ℕ → Prop) : Prop :=
  ∀ g, sym g = true → ¬ LexLt ord φ fun X => φ (img g X)

/-- If the clause `p`, `n` is violated, the image under `g` is larger. -/
noncomputable def lexOk (g : List ℕ) (p n : ℕ) (ord : List ℕ) : Bool :=
  List.rec false (fun x _ r =>
    force (img g x) fun y =>
      sel (x.beq y) r
        (sel (bit n x) (sel (bit n y) r false) (sel (bit p x) (sel (bit p y) r (bit n y)) false))) ord

theorem lexOk_sound {φ : ℕ → Prop} {g : List ℕ} {p n : ℕ} (hp : ∀ i, p.testBit i = true → ¬ φ i)
    (hn : ∀ i, n.testBit i = true → φ i) : ∀ ord, lexOk g p n ord = true → LexLt ord φ fun X => φ (img g X)
  | [], h => by cases h
  | x :: xs, h => by
    change force (img g x) (fun y => sel (x.beq y) (lexOk g p n xs)
      (sel (bit n x) (sel (bit n y) (lexOk g p n xs) false)
        (sel (bit p x) (sel (bit p y) (lexOk g p n xs) (bit n y)) false))) = true at h
    rw [force_eq] at h
    simp only [sel_eq, bit_eq] at h
    have ih := lexOk_sound (g := g) hp hn xs
    unfold LexLt
    split_ifs at h with h1 h2 h3 h4 h5
    · have : x = img g x := Nat.eq_of_beq_eq_true h1
      exact .inr ⟨iff_of_eq (congrArg φ this), ih h⟩
    · exact .inr ⟨iff_of_true (hn _ h2) (hn _ h3), ih h⟩
    · exact .inr ⟨iff_of_false (hp _ h4) (hp _ h5), ih h⟩
    · exact .inl ⟨hp _ h4, hn _ h⟩

/-- The clause is given explicitly. -/
def lexGen (p n : ℕ) (k : ℕ → ℕ → Bool) : Bool := k p n

theorem lexGen_holds {φ : ℕ → Prop} {ord : List ℕ} {sym : List ℕ → Bool} (h : LexMax ord sym φ) {g : List ℕ}
    (hg : sym g = true) {p n : ℕ} (hok : lexOk g p n ord = true) : GenHolds φ (lexGen p n) := by
  refine ⟨_, _, fun f => rfl, ?_⟩
  by_contra hc
  unfold Holds at hc
  push Not at hc
  exact h g hg (lexOk_sound hc.1 hc.2 ord hok)

/-- A code for the restriction of a family to the listed sets. -/
noncomputable def code : List ℕ → (ℕ → Prop) → ℕ
  | [], _ => 0
  | x :: xs, u => (open Classical in if u x then 2 ^ xs.length else 0) + code xs u

theorem code_lt (ord : List ℕ) (u : ℕ → Prop) : code ord u < 2 ^ ord.length := by
  induction ord with
  | nil => simp [code]
  | cons x xs ih =>
    unfold code
    rw [List.length_cons, pow_succ]
    split_ifs <;> omega

theorem code_lt_of_lexLt {u v : ℕ → Prop} : ∀ ord, LexLt ord u v → code ord u < code ord v
  | [], h => h.elim
  | x :: xs, h => by
    unfold code
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := code_lt xs u
      rw [ite_eq_right h1, ite_eq_left h2]; omega
    · have := code_lt_of_lexLt xs h2
      by_cases hv : v x
      · rw [ite_eq_left (h1.2 hv), ite_eq_left hv]; omega
      · rw [ite_eq_right fun h => hv (h1.1 h), ite_eq_right hv]; omega

/-- In a nonempty class of families that is closed under the permutations accepted by `sym` there is one
that is not smaller than any of its images. -/
theorem exists_lexMax (ord : List ℕ) (sym : List ℕ → Bool) (K : (ℕ → Prop) → Prop) {φ₀ : ℕ → Prop} (h₀ : K φ₀)
    (h : ∀ φ g, K φ → sym g = true → K fun X => φ (img g X)) : ∃ φ, K φ ∧ LexMax ord sym φ := by
  have hbdd : BddAbove (code ord '' {φ | K φ}) := ⟨2 ^ ord.length, by rintro _ ⟨φ, _, rfl⟩; exact (code_lt ord φ).le⟩
  have hne : (code ord '' {φ | K φ}).Nonempty := ⟨_, φ₀, h₀, rfl⟩
  obtain ⟨φ, hφ, hmax⟩ := Nat.sSup_mem hne hbdd
  refine ⟨φ, hφ, fun g hg hlt => ?_⟩
  have h1 := code_lt_of_lexLt ord hlt
  have h2 : code ord (fun X => φ (img g X)) ≤ sSup (code ord '' {φ | K φ}) := le_csSup hbdd ⟨_, h φ g hφ hg, rfl⟩
  omega

end Trailcore.Masks
