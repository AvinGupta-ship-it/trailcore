import Trailcore.Blocks
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Refutations about base families, and matroids given by lists

`Rules` collects the data of a finite statement about base families, `Model` its hypotheses, and
`Rules.sound` says that all clauses described in a refutation hold in a model. The second part
constructs matroids from lists of bit masks.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The data of a finite statement: the number of elements, sets known to be in the family, forbidden
patterns, whether the family is irreducible, the order of the sets used for symmetry breaking, sets that are not
valid splits, and whether the family is closed under complements. -/
structure Rules where
  /-- number of elements -/
  size : ℕ
  /-- sets in the family -/
  facts : List ℕ
  /-- forbidden patterns -/
  pats : List Pattern
  /-- no pairing has all its transversals in the family -/
  irr : Bool
  /-- order of the sets -/
  ord : List ℕ
  /-- sets that do not belong to the family together with their complements -/
  inv : List ℕ
  /-- the family is closed under complements -/
  sd : Bool

namespace Rules

/-- A permutation that maps the facts to facts and the invalid splits to invalid splits. -/
noncomputable def sym (R : Rules) (g : List ℕ) : Bool :=
  sel (permOk R.size g) (sel (fold (fun X r => sel (bit (union R.facts) (img g X)) r false) true R.facts)
    (fold (fun X r => sel (bit (union R.inv) (img g X)) r false) true R.inv) false) false

/-- The clause "`X` or its complement is not in the family". -/
def invGen (m X : ℕ) (k : ℕ → ℕ → Bool) : Bool := k 0 ((1 <<< X) ||| (1 <<< (((1 <<< m) - 1) ^^^ X)))

/-- The clause "if `X` is in the family, so is its complement". -/
def compGen (m X : ℕ) (k : ℕ → ℕ → Bool) : Bool := k (1 <<< (((1 <<< m) - 1) ^^^ X)) (1 <<< X)

theorem compGen_holds {φ : ℕ → Prop} {m X : ℕ} (h : φ X → φ (((1 <<< m) - 1) ^^^ X)) : GenHolds φ (compGen m X) := by
  refine ⟨_, _, fun f => rfl, ?_⟩
  by_cases h1 : φ X
  · exact .inl ⟨_, by rw [testBit_shiftLeft_one]; simp, h h1⟩
  · exact .inr ⟨X, by rw [testBit_shiftLeft_one]; simp, h1⟩

theorem invGen_holds {φ : ℕ → Prop} {m X : ℕ} (h : ¬ (φ X ∧ φ (((1 <<< m) - 1) ^^^ X))) : GenHolds φ (invGen m X) := by
  refine ⟨_, _, fun f => rfl, .inr ?_⟩
  by_cases h1 : φ X
  · exact ⟨_, by rw [Nat.testBit_or, testBit_shiftLeft_one, testBit_shiftLeft_one]; simp, fun h2 => h ⟨h1, h2⟩⟩
  · exact ⟨X, by rw [Nat.testBit_or, testBit_shiftLeft_one]; simp, h1⟩

/-- Head and tail of a list. -/
noncomputable def uncons {α : Type} (l : List ℕ) (d : α) (f : ℕ → List ℕ → α) : α :=
  List.rec d (fun a l _ => f a l) l

@[simp] theorem uncons_nil {α : Type} (d : α) (f : ℕ → List ℕ → α) : uncons [] d f = d := rfl
@[simp] theorem uncons_cons {α : Type} (a : ℕ) (l : List ℕ) (d : α) (f : ℕ → List ℕ → α) :
    uncons (a :: l) d f = f a l := rfl

/-- The pattern with number `i`. -/
def pat (R : Rules) (i : ℕ) : Pattern := R.pats.getD i ⟨0, [], []⟩

/-- Validity of a description. The first number selects the kind of the clause: exchange, pairing,
pattern, fact, symmetry, invalid split, complement. -/
noncomputable def ok (R : Rules) (d : List ℕ) : Bool :=
  uncons d false fun t r =>
    sel (t.beq 0) (uncons r false fun A r => uncons r false fun B r => uncons r false fun a _ => exOk R.size A B a)
    (sel (t.beq 1) (sel R.irr (sel ((R.size % 2).beq 0) (permOk R.size r) false) false)
    (sel (t.beq 2) (uncons r false fun i r => uncons r false fun C r =>
      sel (i.blt R.pats.length) (sel (C.blt (2 ^ R.size)) (placeOk R.size (R.pat i).size C r) false) false)
    (sel (t.beq 3) (uncons r false fun X _ => bit (union R.facts) X)
    (sel (t.beq 4) (uncons r false fun p r => uncons r false fun n g => sel (R.sym g) (lexOk g p n R.ord) false)
    (sel (t.beq 5) (uncons r false fun X _ => bit (union R.inv) X)
    (sel (t.beq 6) (sel R.sd (uncons r false fun X _ => X.blt (2 ^ R.size)) false)
      false))))))

/-- The clause of a description. -/
noncomputable def gen (R : Rules) (d : List ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  uncons d false fun t r =>
    sel (t.beq 0) (uncons r false fun A r => uncons r false fun B r => uncons r false fun a _ => exGen R.size A B a k)
    (sel (t.beq 1) (pairGen r k)
    (sel (t.beq 2) (uncons r false fun i r => uncons r false fun C r => patGen (R.pat i) C r k)
    (sel (t.beq 3) (uncons r false fun X _ => factGen X k)
    (sel (t.beq 4) (uncons r false fun p r => uncons r false fun n _ => lexGen p n k)
    (sel (t.beq 5) (uncons r false fun X _ => invGen R.size X k)
      (uncons r false fun X _ => compGen R.size X k))))))

end Rules

/-- The hypotheses about a family. -/
structure Model (R : Rules) (φ : ℕ → Prop) : Prop where
  exchange : Exchange R.size φ
  irr : R.irr = true → Irreducible R.size φ
  facts : ∀ X ∈ R.facts, φ X
  avoids : ∀ P ∈ R.pats, Avoids R.size φ P
  lex : LexMax R.ord R.sym φ
  inv : ∀ X ∈ R.inv, ¬ (φ X ∧ φ (((1 <<< R.size) - 1) ^^^ X))
  sd : R.sd = true → ∀ X < 2 ^ R.size, φ X → φ (((1 <<< R.size) - 1) ^^^ X)

theorem Rules.sound {R : Rules} {φ : ℕ → Prop} (h : Model R φ) (d : List ℕ) (hd : R.ok d = true) :
    GenHolds φ (R.gen d) := by
  unfold Rules.ok at hd
  unfold Rules.gen
  rcases d with _ | ⟨t, r⟩
  · cases hd
  simp only [Rules.uncons_cons, sel_eq] at hd ⊢
  split_ifs at hd with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · simp only [h0, ite_true]
    rcases r with _ | ⟨A, _ | ⟨B, _ | ⟨a, r⟩⟩⟩
    · cases hd
    · cases hd
    · cases hd
    · exact exGen_holds h.exchange hd
  · simp only [h0, h1, ite_true]
    exact pairGen_holds (h.irr h2) (Nat.eq_of_beq_eq_true h3) hd
  · simp only [h0, h1, h4, ite_true]
    rcases r with _ | ⟨i, _ | ⟨C, r⟩⟩
    · cases hd
    · cases hd
    · simp only [Rules.uncons_cons] at hd ⊢
      split_ifs at hd with h5 h6
      refine patGen_holds (h.avoids _ ?_) hd (lt_of_blt h6)
      have := lt_of_blt h5
      unfold Rules.pat
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      exact List.getElem_mem _
  · simp only [h0, h1, h4, h5, ite_true]
    rcases r with _ | ⟨X, r⟩
    · cases hd
    · refine factGen_holds (h.facts X ((testBit_union _ _).1 ?_))
      rw [← bit_eq]; exact hd
  · simp only [h0, h1, h4, h5, h6, ite_true]
    rcases r with _ | ⟨p, _ | ⟨n, g⟩⟩
    · cases hd
    · cases hd
    · simp only [Rules.uncons_cons] at hd ⊢
      split_ifs at hd with h7
      exact lexGen_holds h.lex h7 hd
  · simp only [h0, h1, h4, h5, h6, h7, ite_true]
    rcases r with _ | ⟨X, r⟩
    · cases hd
    · refine Rules.invGen_holds (h.inv X ((testBit_union _ _).1 ?_))
      rw [← bit_eq]; exact hd
  · simp only [h0, h1, h4, h5, h6, h7]
    rcases r with _ | ⟨X, r⟩
    · cases hd
    · exact Rules.compGen_holds (h.sd h9 X (lt_of_blt hd))

/-- An accepted refutation shows that there is no model. -/
theorem Rules.no_model {R : Rules} {t : Sat.Tree} {gs : List (List ℕ)} {k : ℕ} (h : Refuted t k)
    (hk : gs.length = k) (hok : axiomsOk R.ok R.gen t gs 0 = true) (φ : ℕ → Prop) : ¬ Model R φ :=
  fun hm => refutation_sound h hk hok φ (Rules.sound hm)

theorem fold_and {α : Type} (c : α → Bool) (b : Bool) (l : List α) :
    fold (fun a r => sel (c a) r false) b l = true ↔ b = true ∧ ∀ a ∈ l, c a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Masks.fold_cons, sel_eq]
    by_cases h : c a = true
    · rw [ite_eq_left h, ih]; simp [h]
    · rw [ite_eq_right h]; simp [h]

/-- Labels for the symmetric difference of two sets of the same size, with the first set first. -/
theorem exists_labels {T : Type} [DecidableEq T] {B B' : Finset T} {ρ : ℕ} (hρ : 0 < ρ) (h1 : #(B \ B') = ρ)
    (h2 : #(B' \ B) = ρ) : ∃ e : ℕ → T, Labels e (2 * ρ) (symmDiff B B') ∧
      (∀ i < ρ, e i ∈ B \ B') ∧ ∀ i, ρ ≤ i → i < 2 * ρ → e i ∈ B' \ B := by
  let u := (B \ B').equivFinOfCardEq h1
  let w := (B' \ B).equivFinOfCardEq h2
  let e : ℕ → T := fun i => if h : i < ρ then u.symm ⟨i, h⟩ else w.symm ⟨(i - ρ) % ρ, Nat.mod_lt _ hρ⟩
  have e1 : ∀ i (h : i < ρ), e i = u.symm ⟨i, h⟩ := fun i h => by simp only [e, h, dite_true]
  have e2 : ∀ i, ρ ≤ i → ∀ h : i < 2 * ρ, e i = w.symm ⟨i - ρ, by omega⟩ := fun i h h' => by
    simp only [e, not_lt.2 h, dite_false]
    congr 3; exact Nat.mod_eq_of_lt (by omega)
  have m1 : ∀ i < ρ, e i ∈ B \ B' := fun i h => by rw [e1 i h]; exact (u.symm ⟨i, h⟩).2
  have m2 : ∀ i, ρ ≤ i → i < 2 * ρ → e i ∈ B' \ B := fun i h h' => by rw [e2 i h h']; exact (w.symm _).2
  refine ⟨e, ⟨fun i hi j hj h => ?_, ?_⟩, m1, m2⟩
  · have hi : i < 2 * ρ := hi
    have hj : j < 2 * ρ := hj
    rcases Nat.lt_or_ge i ρ with h3 | h3 <;> rcases Nat.lt_or_ge j ρ with h4 | h4
    · rw [e1 i h3, e1 j h4] at h
      exact congrArg Fin.val (u.symm.injective (Subtype.ext h))
    · have h5 := m1 i h3; have h6 := m2 j h4 hj
      rw [h] at h5; exact absurd (mem_sdiff.1 h5).1 (mem_sdiff.1 h6).2
    · have h5 := m2 i h3 hi; have h6 := m1 j h4
      rw [h] at h5; exact absurd (mem_sdiff.1 h5).1 (mem_sdiff.1 h6).2
    · rw [e2 i h3 hi, e2 j h4 hj] at h
      have := congrArg Fin.val (w.symm.injective (Subtype.ext h))
      simp only at this; omega
  · ext t
    simp only [mem_image, mem_range, mem_symmDiff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i ρ with h3 | h3
      · exact .inl (mem_sdiff.1 (m1 i h3))
      · exact .inr (mem_sdiff.1 (m2 i h3 hi))
    · rintro (h | h)
      · refine ⟨u ⟨t, mem_sdiff.2 h⟩, by have := (u ⟨t, mem_sdiff.2 h⟩).2; omega, ?_⟩
        rw [e1 _ (u ⟨t, mem_sdiff.2 h⟩).2]; simp
      · refine ⟨ρ + w ⟨t, mem_sdiff.2 h⟩, by have := (w ⟨t, mem_sdiff.2 h⟩).2; omega, ?_⟩
        rw [e2 _ (by omega) (by have := (w ⟨t, mem_sdiff.2 h⟩).2; omega)]
        simp

/-- A block minor with suitable labels gives a model, if it satisfies the other hypotheses in all labellings. -/
theorem exists_model_of_labels {T : Type} [DecidableEq T] {M : Matroid T} {B B' : Finset T} {R : Rules} {e : ℕ → T}
    (he : Labels e R.size (symmDiff B B')) (hf : ∀ X ∈ R.facts, fam M (B ∩ B') e R.size X)
    (hi : ∀ X ∈ R.inv, mset e R.size X ∉ splits M B B')
    (hsd : R.sd = true → ∀ Y ⊆ symmDiff B B', M.IsBase ((B ∩ B' ∪ Y : Finset T) : Set T) →
      M.IsBase ((B ∩ B' ∪ (symmDiff B B' \ Y) : Finset T) : Set T))
    (hirr : R.irr = true → ¬ ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ)
    (hpat : ∀ P ∈ R.pats, ∀ e, Labels e R.size (symmDiff B B') → Avoids R.size (fam M (B ∩ B') e R.size) P) :
    ∃ φ, Model R φ := by
  have hZ : Disjoint (B ∩ B') (symmDiff B B') := by
    rw [disjoint_left]; intro t h1 h2
    rw [mem_inter] at h1; rw [mem_symmDiff] at h2; tauto
  let K : (ℕ → Prop) → Prop := fun φ => ∃ e, Labels e R.size (symmDiff B B') ∧ φ = fam M (B ∩ B') e R.size ∧
    (∀ X ∈ R.facts, φ X) ∧ ∀ X ∈ R.inv, mset e R.size X ∉ splits M B B'
  obtain ⟨φ, ⟨e', he', rfl, hf, hi⟩, hlex⟩ := exists_lexMax R.ord R.sym K ⟨e, he, rfl, hf, hi⟩ (by
    rintro φ g ⟨e, he, rfl, hf, hi⟩ hg
    unfold Rules.sym at hg
    rw [sel_eq, sel_eq] at hg
    split_ifs at hg with h4 h4'
    obtain ⟨h5, h6⟩ := fam_comp (M := M) (Z := B ∩ B') he h4
    refine ⟨_, h5, h6.symm, fun X hX => hf _ ?_, fun X hX => ?_⟩
    · have := ((fold_and _ _ _).1 h4').2 X hX
      rw [bit_eq, testBit_union] at this; exact this
    · have := ((fold_and _ _ _).1 hg).2 X hX
      rw [bit_eq, testBit_union] at this
      have h7 := hi _ this
      rwa [mset_comp he h4])
  refine ⟨_, fam_exchange he' hZ, fun h => fam_irreducible he' (hirr h), hf, fun P hP => hpat P hP e' he', hlex, ?_,
    fun h X _ hX => ?_⟩
  swap
  · unfold fam at hX ⊢
    rw [mset_xor_full he']; exact hsd h _ (he'.mset_subset X) hX
  rintro X hX ⟨h1, h2⟩
  refine hi X hX ⟨he'.mset_subset X, h1, ?_⟩
  unfold fam at h2
  rwa [mset_xor_full he'] at h2

/-- A block minor with `2 ρ` elements gives a model if it satisfies the hypotheses in all labellings. -/
theorem exists_model {T : Type} [DecidableEq T] {M : Matroid T} {B B' : Finset T} (hB : M.IsBase (B : Set T))
    (hB' : M.IsBase (B' : Set T)) {ρ : ℕ} (hρ : 0 < ρ) (hc : #(symmDiff B B') = 2 * ρ) {R : Rules}
    (hsize : R.size = 2 * ρ) (hinv : R.inv = []) (hsd : R.sd = true → ∀ Y ⊆ symmDiff B B',
      M.IsBase ((B ∩ B' ∪ Y : Finset T) : Set T) → M.IsBase ((B ∩ B' ∪ (symmDiff B B' \ Y) : Finset T) : Set T)) (hfacts : ∀ X ∈ R.facts, X = (1 <<< ρ) - 1 ∨ X = ((1 <<< ρ) - 1) <<< ρ)
    (hirr : R.irr = true → ¬ ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ)
    (hpat : ∀ P ∈ R.pats, ∀ e, Labels e R.size (symmDiff B B') → Avoids R.size (fam M (B ∩ B') e R.size) P) :
    ∃ φ, Model R φ := by
  -- the two differences have `ρ` elements
  have h0 : #B = #B' := by
    have := hB.ncard_eq_ncard_of_isBase hB'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  have h1 : #(B \ B') + #(B' \ B) = 2 * ρ := by
    rw [← hc, symmDiff_def]
    exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
  have h2 := card_sdiff_add_card_inter B B'
  have h3 := card_sdiff_add_card_inter B' B
  rw [inter_comm] at h3
  obtain ⟨e, he, he1, he2⟩ := exists_labels hρ (by omega : #(B \ B') = ρ) (by omega : #(B' \ B) = ρ)
  refine exists_model_of_labels (hsize ▸ he) (fun X hX => ?_) (fun X hX => ?_) hsd hirr hpat
  swap
  · rw [hinv] at hX; exact absurd hX List.not_mem_nil
  · have hb : ∀ X, (∀ i < 2 * ρ, X.testBit i = true ↔ i < ρ) → mset e R.size X = B \ B' := by
      intro X hX
      ext t
      rw [mem_mset, hsize]
      constructor
      · rintro ⟨i, hi, h4, rfl⟩; exact he1 i ((hX i hi).1 h4)
      · intro ht
        obtain ⟨i, hi, rfl⟩ := he.exists_lt (mem_symmDiff.2 (.inl (mem_sdiff.1 ht)))
        refine ⟨i, hi, (hX i hi).2 ?_, rfl⟩
        by_contra h4
        exact (mem_sdiff.1 ht).2 (mem_sdiff.1 (he2 i (not_lt.1 h4) hi)).1
    have hb' : ∀ X, (∀ i < 2 * ρ, X.testBit i = true ↔ ρ ≤ i) → mset e R.size X = B' \ B := by
      intro X hX
      ext t
      rw [mem_mset, hsize]
      constructor
      · rintro ⟨i, hi, h4, rfl⟩; exact he2 i ((hX i hi).1 h4) hi
      · intro ht
        obtain ⟨i, hi, rfl⟩ := he.exists_lt (mem_symmDiff.2 (.inr (mem_sdiff.1 ht)))
        refine ⟨i, hi, (hX i hi).2 ?_, rfl⟩
        by_contra h4
        exact (mem_sdiff.1 ht).2 (mem_sdiff.1 (he1 i (not_le.1 h4))).1
    unfold fam
    rcases hfacts X hX with rfl | rfl
    · rw [hb _ fun i _ => by rw [testBit_full, decide_eq_true_eq]]
      convert hB using 2
      ext t; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rw [hb' _ fun i hi => by
        rw [Nat.testBit_shiftLeft, testBit_full, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · exact fun h => h.1
        · exact fun h => ⟨h, by omega⟩]
      convert hB' using 2
      ext t; simp only [mem_union, mem_inter, mem_sdiff]; tauto

/-! ### Matroids given by lists of bit masks -/

/-- The number `i` as an element of `Fin k`. -/
def lab (k : ℕ) [NeZero k] (i : ℕ) : Fin k := Fin.ofNat k i

theorem labels_lab (k : ℕ) [NeZero k] : Labels (lab k) k univ := by
  have h : ∀ i (hi : i < k), lab k i = ⟨i, hi⟩ := fun i hi => Fin.ext (Nat.mod_eq_of_lt hi)
  refine ⟨fun i hi j hj h' => ?_, ?_⟩
  · rw [h i hi, h j hj] at h'; exact congrArg Fin.val h'
  · ext t; simp only [mem_image, mem_range, mem_univ, iff_true]; exact ⟨t, t.2, h t t.2⟩

/-- Numbers below `2 ^ k` are determined by their sets of labels. -/
theorem mset_lab_inj {k : ℕ} [NeZero k] {X Y : ℕ} (hX : X < 2 ^ k) (hY : Y < 2 ^ k)
    (h : mset (lab k) k X = mset (lab k) k Y) : X = Y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < k
  · rw [Bool.eq_iff_iff, ← (labels_lab k).mem_mset_apply hi, ← (labels_lab k).mem_mset_apply hi, h]
  · have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (hX.trans_le this), Nat.testBit_lt_two_pow (hY.trans_le this)]

/-- The elements that can replace `a` in the member `A` of the family with characteristic number `T`, together
with `a`. -/
noncomputable def replacements (k T A a : ℕ) : ℕ :=
  force (A ^^^ (1 <<< a)) fun D =>
    Masks.fold (fun b s => sel (sel (bit D b) false (bit T (D ||| (1 <<< b)))) (s ||| (1 <<< b)) s) 0 (List.range k)

theorem testBit_replacements {k T A a b : ℕ} : (replacements k T A a).testBit b = true ↔
    b < k ∧ (A ^^^ (1 <<< a)).testBit b = false ∧ T.testBit ((A ^^^ (1 <<< a)) ||| (1 <<< b)) = true := by
  unfold replacements
  rw [force_eq, testBit_fold (fun b => b) (fun b => sel (bit (A ^^^ (1 <<< a)) b) false (bit T ((A ^^^ (1 <<< a)) ||| (1 <<< b))))]
  constructor
  · rintro ⟨c, h1, h2, rfl⟩
    rw [sel_eq, bit_eq, bit_eq] at h2
    split_ifs at h2 with h3
    exact ⟨List.mem_range.1 h1, by simpa using h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨b, List.mem_range.2 h1, by rw [sel_eq, bit_eq, bit_eq, h2]; exact h3, rfl⟩

/-- The listed masks are the bases of a matroid. -/
noncomputable def listOk (k : ℕ) (L : List ℕ) : Bool :=
  force (union L) fun T => sel (T.beq 0) false
    (Masks.fold (fun A r => sel (A.blt (2 ^ k)) (Masks.fold (fun a r => sel (bit A a) (force (replacements k T A a) fun N =>
      Masks.fold (fun B r => sel ((N &&& B).beq 0) false r) r L) r) r (List.range k)) false) true L)

theorem listOk_iff {k : ℕ} {L : List ℕ} (h : listOk k L = true) :
    L ≠ [] ∧ (∀ X ∈ L, X < 2 ^ k) ∧ Exchange k (· ∈ L) := by
  unfold listOk at h
  rw [force_eq, sel_eq] at h
  split_ifs at h with h1
  -- the innermost loop
  have in1 : ∀ (N : ℕ) (r : Bool) (l : List ℕ), Masks.fold (fun B r => sel ((N &&& B).beq 0) false r) r l = true →
      r = true ∧ ∀ B ∈ l, N &&& B ≠ 0 := by
    intro N r l
    induction l with
    | nil => intro h; exact ⟨h, fun B hB => absurd hB List.not_mem_nil⟩
    | cons B l ih =>
      intro h
      rw [Masks.fold_cons, sel_eq] at h
      split_ifs at h with h2
      obtain ⟨h3, h4⟩ := ih h
      refine ⟨h3, fun B' hB' => ?_⟩
      rcases List.mem_cons.1 hB' with rfl | hB'
      · intro h5; exact h2 (by rw [h5]; rfl)
      · exact h4 B' hB'
  -- the loop over the elements of a basis
  have in2 : ∀ (A : ℕ) (r : Bool) (l : List ℕ), Masks.fold (fun a r => sel (bit A a)
      (force (replacements k (union L) A a) fun N => Masks.fold (fun B r => sel ((N &&& B).beq 0) false r) r L) r) r l = true →
      r = true ∧ ∀ a ∈ l, A.testBit a = true → ∀ B ∈ L, replacements k (union L) A a &&& B ≠ 0 := by
    intro A r l
    induction l with
    | nil => intro h; exact ⟨h, fun a ha => absurd ha List.not_mem_nil⟩
    | cons a l ih =>
      intro h
      rw [Masks.fold_cons, sel_eq, force_eq, bit_eq] at h
      split_ifs at h with h2
      · obtain ⟨h3, h4⟩ := in1 _ _ _ h
        obtain ⟨h5, h6⟩ := ih h3
        refine ⟨h5, fun a' ha' => ?_⟩
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact fun _ => h4
        · exact h6 a' ha'
      · obtain ⟨h5, h6⟩ := ih h
        refine ⟨h5, fun a' ha' => ?_⟩
        rcases List.mem_cons.1 ha' with rfl | ha'
        · exact fun h => absurd h h2
        · exact h6 a' ha'
  have in3 : ∀ (l : List ℕ), Masks.fold (fun A r => sel (A.blt (2 ^ k)) (Masks.fold (fun a r => sel (bit A a)
      (force (replacements k (union L) A a) fun N => Masks.fold (fun B r => sel ((N &&& B).beq 0) false r) r L) r) r
        (List.range k)) false) true l = true →
      ∀ A ∈ l, A < 2 ^ k ∧ ∀ a < k, A.testBit a = true → ∀ B ∈ L, replacements k (union L) A a &&& B ≠ 0 := by
    intro l
    induction l with
    | nil => intro _ A hA; exact absurd hA List.not_mem_nil
    | cons A l ih =>
      intro h
      rw [Masks.fold_cons, sel_eq] at h
      split_ifs at h with h2
      obtain ⟨h3, h4⟩ := in2 _ _ _ h
      intro A' hA'
      rcases List.mem_cons.1 hA' with rfl | hA'
      · exact ⟨lt_of_blt h2, fun a ha => h4 a (List.mem_range.2 ha)⟩
      · exact ih h3 A' hA'
  have h2 := in3 L h
  refine ⟨?_, fun X hX => (h2 X hX).1, fun A B a ha hAa hBa hA hB => ?_⟩
  · rintro rfl; exact h1 rfl
  · obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero ((h2 A hA).2 a ha hAa B hB)
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    obtain ⟨h3, h4, h5⟩ := testBit_replacements.1 hb.1
    have hab : a ≠ b := by rintro rfl; rw [hBa] at hb; exact absurd hb.2 (by simp)
    rw [Nat.testBit_xor, testBit_shiftLeft_one, decide_eq_false hab, Bool.xor_false] at h4
    exact ⟨b, h3, hb.2, h4, (testBit_union _ _).1 h5⟩

/-- The matroid on `Fin k` with the listed bases. -/
noncomputable def listMatroid (k : ℕ) [NeZero k] (L : List ℕ) (h : listOk k L = true) : Matroid (Fin k) :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ (fun B => ∃ X ∈ L, B = (mset (lab k) k X : Set (Fin k)))
    (by
      obtain ⟨X, hX⟩ := List.exists_mem_of_ne_nil L (listOk_iff h).1
      exact ⟨_, X, hX, rfl⟩)
    (by
      rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ t ⟨ht, ht'⟩
      obtain ⟨a, ha, hXa, rfl⟩ := mem_mset.1 (mem_coe.1 ht)
      have hYa : Y.testBit a = false := by
        cases hYa : Y.testBit a
        · rfl
        · exact absurd (mem_coe.2 (((labels_lab k).mem_mset_apply ha).2 hYa)) ht'
      obtain ⟨b, hb, hYb, hXb, hmem⟩ := (listOk_iff h).2.2 X Y a ha hXa hYa hX hY
      refine ⟨lab k b, ⟨mem_coe.2 (((labels_lab k).mem_mset_apply hb).2 hYb), fun h' => ?_⟩, _, hmem, ?_⟩
      · have := ((labels_lab k).mem_mset_apply hb).1 (mem_coe.1 h')
        rw [hXb] at this; cases this
      · ext t
        obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
        have hinj := (labels_lab k).inj
        rw [mem_coe, (labels_lab k).mem_mset_apply hi, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
          (labels_lab k).mem_mset_apply hi, Set.mem_singleton_iff, Nat.testBit_or, Nat.testBit_xor,
          testBit_shiftLeft_one, testBit_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq]
        have e1 : lab k i = lab k a ↔ i = a := ⟨fun h => hinj hi ha h, fun h => h ▸ rfl⟩
        have e2 : lab k i = lab k b ↔ i = b := ⟨fun h => hinj hi hb h, fun h => h ▸ rfl⟩
        rw [e1, e2]
        by_cases h3 : a = i
        · subst h3
          rw [hXa, decide_eq_true rfl]
          constructor
          · rintro (h4 | h4)
            · exact .inr h4.symm
            · exact absurd rfl h4.2
          · rintro (h4 | h4)
            · exact absurd h4 Bool.false_ne_true
            · exact .inl h4.symm
        · rw [decide_eq_false h3, Bool.xor_false]
          constructor
          · rintro (h4 | h4)
            · exact .inr h4.symm
            · exact .inl h4.1
          · rintro (h4 | h4)
            · exact .inr ⟨h4, Ne.symm h3⟩
            · exact .inl h4.symm)
    (fun _ _ => Set.subset_univ _)

theorem listMatroid_isBase {k : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) {X : ℕ} (hX : X < 2 ^ k) :
    (listMatroid k L h).IsBase (mset (lab k) k X : Set (Fin k)) ↔ X ∈ L := by
  change (∃ Y ∈ L, (mset (lab k) k X : Set (Fin k)) = mset (lab k) k Y) ↔ _
  constructor
  · rintro ⟨Y, hY, h'⟩
    rw [mset_lab_inj hX ((listOk_iff h).2.1 Y hY) (coe_injective h')]; exact hY
  · intro hX'; exact ⟨X, hX', rfl⟩

@[simp] theorem listMatroid_ground {k : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) :
    (listMatroid k L h).E = Set.univ := rfl

/-- Number of elements of a mask. -/
noncomputable def pop (k X : ℕ) : ℕ := fold (fun i r => sel (bit X i) (r + 1) r) 0 (List.range k)

theorem card_mset_lab {k : ℕ} [NeZero k] (X : ℕ) : #(mset (lab k) k X) = pop k X := by
  have h1 : #(mset (lab k) k X) = #((range k).filter fun i => X.testBit i = true) := by
    refine card_image_of_injOn fun i hi j hj h => (labels_lab k).inj ?_ ?_ h
    · exact mem_range.1 (mem_filter.1 hi).1
    · exact mem_range.1 (mem_filter.1 hj).1
  have h2 : ∀ l : List ℕ, fold (fun i r => sel (bit X i) (r + 1) r) 0 l = (l.filter fun i => X.testBit i).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Masks.fold_cons, ih, sel_eq, bit_eq, List.filter_cons]
      split_ifs <;> simp
  rw [h1, pop, h2]
  have h3 : ((range k).filter fun i => X.testBit i = true) = ((List.range k).filter fun i => X.testBit i).toFinset := by
    ext i; simp
  rw [h3, List.toFinset_card_of_nodup (List.nodup_range.filter _)]

/-- The two lists of a pattern contain all sets with `r` elements, the first one only such sets. -/
noncomputable def patternOk (P : Pattern) (r : ℕ) : Bool :=
  sel (fold (fun X s => sel ((pop P.size X).beq r) s false) true P.ins)
    (force (union P.ins ||| union P.outs) fun U =>
      fold (fun X s => sel (sel ((pop P.size X).beq r) (bit U X) true) s false) true (List.range (2 ^ P.size))) false

theorem describes_list {P : Pattern} [NeZero P.size] (h : listOk P.size P.ins = true) {r : ℕ}
    (hr : patternOk P r = true) : Describes P (listMatroid P.size P.ins h) (lab P.size) univ r := by
  unfold patternOk at hr
  rw [sel_eq, force_eq] at hr
  split_ifs at hr with h1
  have h2 := ((fold_and _ _ _).1 h1).2
  have h3 := ((fold_and _ _ _).1 hr).2
  refine ⟨by simp, labels_lab _, List.exists_mem_of_ne_nil _ (listOk_iff h).1,
    fun X hX => listMatroid_isBase h hX, fun X hX => ?_, fun X hX hc => ?_⟩
  · rw [card_mset_lab]; exact Nat.eq_of_beq_eq_true (h2 X hX)
  · have h4 := h3 X (List.mem_range.2 hX)
    rw [card_mset_lab] at hc
    rw [hc, sel_eq] at h4
    have h5 : r.beq r = true := by simp
    rw [ite_eq_left h5, bit_eq, Nat.testBit_or, Bool.or_eq_true, testBit_union, testBit_union] at h4
    exact h4

end Trailcore
