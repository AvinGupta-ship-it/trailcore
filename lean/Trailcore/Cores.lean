import Trailcore.Tests

/-!
# Trail cores of small rank

* `trailCore_exchange`, `trailCore_selfDual`: Computation 4.5. For `r ≤ 6` every trail core on `2 r` elements is
  the family of bases of an identically self-dual matroid.
* `not_isTrailCore_of_refuted`: a test for the absence of trail cores inside a list of sets.

The refutations use conditions (H) and (S), the latter for words with two passes.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The member of a complementary pair that contains the element `0`. -/
noncomputable def key (m X : ℕ) : ℕ := sel (bit X 0) X (full m ^^^ X)

/-- A family of sets as a predicate on masks. -/
def cfam {T : Type} [DecidableEq T] (C : Set (Finset T)) (e : ℕ → T) (m : ℕ) : ℕ → Prop := fun X => mset e m X ∈ C

/-- The data of a statement about trail cores. -/
structure CoreRules where
  /-- number of elements -/
  size : ℕ
  /-- characteristic number of a family that contains the trail core -/
  family : ℕ
  /-- the list of the same family; empty if it is not needed -/
  list : List ℕ
  /-- members of the trail core -/
  facts : List ℕ
  /-- sets that are not in the trail core -/
  nons : List ℕ

namespace CoreRules
open Rules

/-- The union of the variables of the listed sets, as far as they are in the family. -/
noncomputable def vars (R : CoreRules) (l : List ℕ) : ℕ :=
  Masks.fold (fun X r => sel (bit R.family X) (r ||| (1 <<< key R.size X)) r) 0 l

/-- The sets `X - p + q` with `p ∈ P` and `q ∈ Q`. -/
noncomputable def arcs (R : CoreRules) (X P Q : ℕ) : List ℕ :=
  (elems R.size P).flatMap fun p => (elems R.size Q).map fun q => (X ^^^ (1 <<< p)) ||| (1 <<< q)

/-- Validity of a description. -/
noncomputable def ok (R : CoreRules) (d : List ℕ) : Bool :=
  uncons d false fun t r =>
    sel (t.beq 0) (uncons r false fun X r => uncons r false fun P r => uncons r false fun Q _ =>
      sel (X.blt (2 ^ R.size)) (sel ((P &&& X).beq P) (sel ((Q &&& (full R.size ^^^ X)).beq Q)
        ((R.size).blt (2 * (pop R.size P + pop R.size Q))) false) false) false)
    (sel (t.beq 1) (uncons r false fun X r => uncons r false fun p₁ r => uncons r false fun q₁ r =>
      uncons r false fun p₂ r => uncons r false fun q₂ _ =>
        sel (X.blt (2 ^ R.size)) (sel (sel (bit X p₁) (bit X p₂) false)
          (sel (sel (sel (bit X q₁) false (!bit X q₂)) (sel (q₁.blt R.size) (q₂.blt R.size) false) false)
            (sel (p₁.beq p₂) false (!q₁.beq q₂)) false) false) false)
    (sel (t.beq 2) (uncons R.list false fun _ _ => true)
    (sel (t.beq 3) (uncons r false fun X _ => anyB (fun Y => Y.beq X) R.facts)
    (sel (t.beq 4) (uncons r false fun X _ => anyB (fun Y => Y.beq X) R.nons) false))))

/-- The clause of a description. -/
noncomputable def gen (R : CoreRules) (d : List ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  uncons d false fun t r =>
    sel (t.beq 0) (uncons r false fun X r => uncons r false fun P r => uncons r false fun Q _ =>
      k (R.vars (R.arcs X P Q)) (1 <<< key R.size X))
    (sel (t.beq 1) (uncons r false fun X r => uncons r false fun p₁ r => uncons r false fun q₁ r =>
      uncons r false fun p₂ r => uncons r false fun q₂ _ => force (X ^^^ (1 <<< p₁)) fun Y => force (Y ||| (1 <<< q₁)) fun A =>
        k (R.vars [Y ||| (1 <<< q₂), (A ^^^ (1 <<< p₂)) ||| (1 <<< q₂)])
          (Masks.fold (fun Z r => r ||| (1 <<< key R.size Z)) 0 [X, A, (X ^^^ (1 <<< p₂)) ||| (1 <<< q₂)]))
    (sel (t.beq 2) (k (R.vars R.list) 0)
    (sel (t.beq 3) (uncons r false fun X _ => k (1 <<< key R.size X) 0)
      (uncons r false fun X _ => k 0 (1 <<< key R.size X)))))

end CoreRules

/-- The hypotheses about a family of sets. -/
structure CoreModel (R : CoreRules) (φ : ℕ → Prop) : Prop where
  small : ∀ X, φ X → X < 2 ^ R.size
  even : ∀ X, φ X → R.size = 2 * pop R.size X
  compl : ∀ X, φ X → φ (full R.size ^^^ X)
  family : ∀ X < 2 ^ R.size, φ X → R.family.testBit X = true
  hall : ∀ X P Q, φ X → P &&& X = P → Q &&& (full R.size ^^^ X) = Q → R.size < 2 * (pop R.size P + pop R.size Q) →
    ∃ p < R.size, P.testBit p = true ∧ ∃ q < R.size, Q.testBit q = true ∧ φ ((X ^^^ (1 <<< p)) ||| (1 <<< q))
  seq : ∀ X p₁ q₁ p₂ q₂, φ X → p₁ < R.size → q₁ < R.size → p₂ < R.size → q₂ < R.size → X.testBit p₁ = true → X.testBit p₂ = true →
    X.testBit q₁ = false → X.testBit q₂ = false → p₁ ≠ p₂ → q₁ ≠ q₂ → φ ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₁)) →
    φ ((X ^^^ (1 <<< p₂)) ||| (1 <<< q₂)) → ¬ φ ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₂)) →
    φ ((((X ^^^ (1 <<< p₁)) ||| (1 <<< q₁)) ^^^ (1 <<< p₂)) ||| (1 <<< q₂))
  list : R.list ≠ [] → ∃ X ∈ R.list, φ X
  facts : ∀ X ∈ R.facts, φ X
  nons : ∀ X ∈ R.nons, X < 2 ^ R.size ∧ ¬ φ X

namespace CoreModel
variable {R : CoreRules} {φ : ℕ → Prop}

theorem full_full (m X : ℕ) : full m ^^^ (full m ^^^ X) = X := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem key_iff (h : CoreModel R φ) (X : ℕ) : φ (key R.size X) ↔ φ X := by
  unfold key
  rw [sel_eq]
  split_ifs
  · rfl
  · exact ⟨fun h' => full_full R.size X ▸ h.compl _ h', h.compl X⟩

theorem vars_iff (h : CoreModel R φ) {l : List ℕ} {X : ℕ} (hX : X ∈ l) (hφ : φ X) :
    ∃ i, (R.vars l).testBit i = true ∧ φ i := by
  refine ⟨key R.size X, (testBit_fold (fun X => key R.size X) (fun X => bit R.family X) l _).2
    ⟨X, hX, ?_, rfl⟩, (h.key_iff X).2 hφ⟩
  rw [bit_eq]; exact h.family X (h.small X hφ) hφ

theorem sound (h : CoreModel R φ) (d : List ℕ) (hd : R.ok d = true) : GenHolds φ (R.gen d) := by
  have shift : ∀ {i j : ℕ}, (1 <<< i).testBit j = true ↔ i = j := fun {i j} => by
    rw [testBit_shiftLeft_one, decide_eq_true_eq]
  unfold CoreRules.ok at hd
  unfold CoreRules.gen
  rcases d with _ | ⟨t, r⟩
  · cases hd
  simp only [Rules.uncons_cons, sel_eq] at hd ⊢
  by_cases h0 : t.beq 0 = true
  · -- condition (H)
    rw [ite_eq_left h0] at hd; simp only [h0, ite_true]
    rcases r with _ | ⟨X, _ | ⟨P, _ | ⟨Q, r⟩⟩⟩
    · cases hd
    · cases hd
    · cases hd
    simp only [Rules.uncons_cons] at hd ⊢
    split_ifs at hd with h1 h2 h3
    refine ⟨_, _, fun f => rfl, ?_⟩
    by_cases hX : φ X
    · obtain ⟨p, hp, hPp, q, hq, hQq, h4⟩ := h.hall X P Q hX (Nat.eq_of_beq_eq_true h2) (Nat.eq_of_beq_eq_true h3) (lt_of_blt hd)
      refine .inl (h.vars_iff ?_ h4)
      exact List.mem_flatMap.2 ⟨p, mem_elems.2 ⟨hp, hPp⟩, List.mem_map.2 ⟨q, mem_elems.2 ⟨hq, hQq⟩, rfl⟩⟩
    · exact .inr ⟨_, shift.2 rfl, fun h' => hX ((h.key_iff X).1 h')⟩
  by_cases h1 : t.beq 1 = true
  · -- condition (S)
    rw [ite_eq_right h0, ite_eq_left h1] at hd; simp only [Bool.eq_false_iff.2 h0, h1, Bool.false_eq_true, ite_false, ite_true]
    rcases r with _ | ⟨X, _ | ⟨p₁, _ | ⟨q₁, _ | ⟨p₂, _ | ⟨q₂, r⟩⟩⟩⟩⟩
    · cases hd
    · cases hd
    · cases hd
    · cases hd
    · cases hd
    simp only [Rules.uncons_cons, bit_eq] at hd ⊢
    split_ifs at hd with g1 <;> try exact False.elim ‹False›
    refine ⟨_, _, fun f => by beta_reduce; rw [force_eq, force_eq], ?_⟩
    have hXlt := lt_of_blt g1
    have small : ∀ i, X.testBit i = true → i < R.size := fun i hi => by
      by_contra hc
      rw [Nat.testBit_lt_two_pow (hXlt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hi
      cases hi
    have neg : ∀ Z ∈ [X, (X ^^^ (1 <<< p₁)) ||| (1 <<< q₁), (X ^^^ (1 <<< p₂)) ||| (1 <<< q₂)], ¬ φ Z →
        ∃ i, (Masks.fold (fun Z r => r ||| (1 <<< key R.size Z)) 0
          [X, (X ^^^ (1 <<< p₁)) ||| (1 <<< q₁), (X ^^^ (1 <<< p₂)) ||| (1 <<< q₂)]).testBit i = true ∧ ¬ φ i :=
      fun Z hZ hφ => ⟨_, (testBit_fold' _ _ _).2 ⟨Z, hZ, rfl⟩, fun h' => hφ ((h.key_iff Z).1 h')⟩
    by_cases f1 : φ X
    · by_cases f2 : φ ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₁))
      · by_cases f3 : φ ((X ^^^ (1 <<< p₂)) ||| (1 <<< q₂))
        · by_cases f4 : φ ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₂))
          · exact .inl (h.vars_iff List.mem_cons_self f4)
          · refine .inl (h.vars_iff (List.mem_cons_of_mem _ List.mem_cons_self)
              (h.seq X p₁ q₁ p₂ q₂ f1 (small _ (by assumption)) (lt_of_blt (by assumption)) (small _ (by assumption))
                (lt_of_blt (by assumption)) (by assumption) (by assumption) (by simp_all) (by simp_all) ?_ ?_ f2 f3 f4))
            · rintro rfl; simp_all
            · rintro rfl; simp_all
        · exact .inr (neg _ (by simp) f3)
      · exact .inr (neg _ (by simp) f2)
    · exact .inr (neg _ (by simp) f1)
  by_cases h2 : t.beq 2 = true
  · simp only [Bool.eq_false_iff.2 h0, Bool.eq_false_iff.2 h1, h2, Bool.false_eq_true, ite_false, ite_true]
    refine ⟨_, _, fun f => rfl, ?_⟩
    have hl : R.list ≠ [] := by
      intro hl
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, hl] at hd; cases hd
    obtain ⟨X, hX, hφ⟩ := h.list hl
    exact .inl (h.vars_iff hX hφ)
  by_cases h3 : t.beq 3 = true
  · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3] at hd
    simp only [Bool.eq_false_iff.2 h0, Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, h3, Bool.false_eq_true, ite_false, ite_true]
    rcases r with _ | ⟨X, r⟩
    · cases hd
    obtain ⟨Y, hY, e⟩ := anyB_iff.1 hd
    obtain rfl := Nat.eq_of_beq_eq_true e
    exact ⟨_, _, fun f => rfl, .inl ⟨_, shift.2 rfl, (h.key_iff Y).2 (h.facts Y hY)⟩⟩
  · by_cases h4 : t.beq 4 = true
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4] at hd
      simp only [Bool.eq_false_iff.2 h0, Bool.eq_false_iff.2 h1, Bool.eq_false_iff.2 h2, Bool.eq_false_iff.2 h3, Bool.false_eq_true,
        ite_false]
      rcases r with _ | ⟨X, r⟩
      · cases hd
      obtain ⟨Y, hY, e⟩ := anyB_iff.1 hd
      obtain rfl := Nat.eq_of_beq_eq_true e
      exact ⟨_, _, fun f => rfl, .inr ⟨_, shift.2 rfl, fun h' => (h.nons Y hY).2 ((h.key_iff Y).1 h')⟩⟩
    · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at hd; cases hd

theorem not_model {t : Sat.Tree} {gs : List (List ℕ)} {k : ℕ} (h : Refuted t k)
    (hk : gs.length = k) (hok : axiomsOk R.ok R.gen t gs 0 = true) (φ : ℕ → Prop) : ¬ CoreModel R φ :=
  fun hm => refutation_sound h hk hok φ hm.sound

end CoreModel

/-! ### Trail cores as models -/

section
variable {T : Type} [DecidableEq T] {S : Finset T} {C : Set (Finset T)} {e : ℕ → T} {m : ℕ}

theorem mset_exchange (h : Labels e m S) {X p q : ℕ} (hp : p < m) (hq : q < m) (hXp : X.testBit p = true)
    (hXq : X.testBit q = false) : mset e m ((X ^^^ (1 <<< p)) ||| (1 <<< q)) = insert (e q) ((mset e m X).erase (e p)) := by
  have hbit : ∀ i, ((X ^^^ (1 <<< p)) ||| (1 <<< q)).testBit i = true ↔ (X.testBit i = true ∧ i ≠ p) ∨ i = q := by
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_shiftLeft_one, testBit_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h2 : p = i
    · subst h2
      rw [hXp, decide_eq_true rfl]
      exact ⟨fun h => h.elim (fun h => absurd h Bool.false_ne_true) fun h => .inr h.symm,
        fun h => h.elim (fun h => absurd rfl h.2) fun h => .inr h.symm⟩
    · rw [decide_eq_false h2, Bool.xor_false]
      exact ⟨fun h => h.imp (fun h => ⟨h, Ne.symm h2⟩) Eq.symm, fun h => h.imp (fun h => h.1) Eq.symm⟩
  ext t
  rw [mem_mset, mem_insert, mem_erase, mem_mset]
  simp only [hbit]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩ | rfl, rfl⟩
    · exact .inr ⟨fun h' => h2 (h.inj hi hp h'), i, hi, h1, rfl⟩
    · exact .inl rfl
  · rintro (rfl | ⟨h1, i, hi, h2, rfl⟩)
    · exact ⟨q, hq, .inr rfl, rfl⟩
    · exact ⟨i, hi, .inl ⟨h2, fun h' => h1 (h' ▸ rfl)⟩, rfl⟩

theorem card_mset (h : Labels e m S) (X : ℕ) : #(mset e m X) = pop m X := by
  have h1 : #(mset e m X) = #((range m).filter fun i => X.testBit i = true) := by
    refine card_image_of_injOn fun i hi j hj h' => h.inj ?_ ?_ h'
    · exact mem_range.1 (mem_filter.1 hi).1
    · exact mem_range.1 (mem_filter.1 hj).1
  rcases m with _ | m
  · rw [h1]; simp [pop]
  · rw [h1, ← card_mset_lab (k := m + 1)]
    symm
    refine card_image_of_injOn fun i hi j hj h' => (labels_lab (m + 1)).inj ?_ ?_ h'
    · exact mem_range.1 (mem_filter.1 hi).1
    · exact mem_range.1 (mem_filter.1 hj).1

theorem mset_full (h : Labels e m S) (X : ℕ) : mset e m (full m ^^^ X) = S \ mset e m X := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, h1, rfl⟩ := mem_mset.1 ht
    rw [full_xor_testBit hi] at h1
    refine mem_sdiff.2 ⟨h.mem hi, fun h2 => ?_⟩
    rw [h.mem_mset_apply hi] at h2; rw [h2] at h1; cases h1
  · intro ht
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    obtain ⟨i, hi, rfl⟩ := h.exists_lt h1
    rw [h.mem_mset_apply hi] at h2 ⊢
    rw [full_xor_testBit hi]; simpa using h2

/-- The members of a trail core contain half of the elements. -/
theorem IsTrailCore.two_mul_card (hC : IsTrailCore S C) {X : Finset T} (hX : X ∈ C) : 2 * #X = #S := by
  have half : ∀ {X : Finset T}, X ∈ C → #X ≤ #(S \ X) := fun {X} hX => by
    obtain ⟨Q, hQ, h1, _⟩ := hC.hall X hX X Subset.rfl
    exact h1.trans (card_le_card hQ)
  have h1 := half hX
  have h2 := half (hC.compl X hX)
  rw [Finset.sdiff_sdiff_eq_self (hC.subset X hX)] at h2
  have h3 := card_sdiff_add_card_eq_card (hC.subset X hX)
  omega

/-- A trail core gives a model of the rules, in every labelling that satisfies the facts. -/
theorem IsTrailCore.model (hC : IsTrailCore S C) (h : Labels e m S) (hm : 0 < m) {R : CoreRules} (hs : R.size = m)
    (hfam : ∀ X < 2 ^ m, mset e m X ∈ C → R.family.testBit X = true) (hlist : R.list ≠ [] → ∃ X ∈ R.list, X < 2 ^ m ∧ mset e m X ∈ C)
    (hfacts : ∀ X ∈ R.facts, X < 2 ^ m ∧ mset e m X ∈ C) (hnons : ∀ X ∈ R.nons, X < 2 ^ m ∧ mset e m X ∉ C) :
    CoreModel R fun X => X < 2 ^ m ∧ mset e m X ∈ C := by
  subst hs
  have hcard : #S = R.size := by rw [← h.image, card_image_of_injOn (by intro i hi j hj; exact h.inj (mem_range.1 hi) (mem_range.1 hj)), card_range]
  have lt_ex : ∀ {X p q : ℕ}, X < 2 ^ R.size → p < R.size → q < R.size → (X ^^^ (1 <<< p)) ||| (1 <<< q) < 2 ^ R.size :=
    fun hX hp hq => Nat.or_lt_two_pow (Nat.xor_lt_two_pow hX (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hp))
      (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hq)
  have small : ∀ {X i : ℕ}, X < 2 ^ R.size → X.testBit i = true → i < R.size := fun {X i} hX hi => by
    by_contra hc
    rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hi
    cases hi
  refine ⟨fun X hX => hX.1, fun X hX => ?_, fun X hX => ⟨full_xor_lt hX.1, ?_⟩, fun X hX hφ => hfam X hX hφ.2, ?_, ?_, ?_, hfacts,
    fun X hX => ⟨(hnons X hX).1, fun h' => (hnons X hX).2 h'.2⟩⟩
  · rw [← card_mset h, hC.two_mul_card hX.2, hcard]
  · rw [mset_full h]; exact hC.compl _ hX.2
  · -- condition (H)
    rintro X P Q ⟨hX, hXC⟩ hP hQ hlt
    have hPX : ∀ i, P.testBit i = true → X.testBit i = true := fun i hi => by
      rw [← hP, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
    have hPlt : ∀ i, P.testBit i = true → i < R.size := fun i hi => small hX (hPX i hi)
    have hQX : ∀ i, Q.testBit i = true → i < R.size ∧ X.testBit i = false := fun i hi => by
      rw [← hQ, Nat.testBit_and, Bool.and_eq_true] at hi
      have h1 := small (full_xor_lt hX) hi.2
      rw [full_xor_testBit h1] at hi
      exact ⟨h1, by simpa using hi.2⟩
    have hPsub : mset e R.size P ⊆ mset e R.size X := fun t ht => by
      obtain ⟨i, hi, h1, rfl⟩ := mem_mset.1 ht; exact mem_mset.2 ⟨i, hi, hPX i h1, rfl⟩
    obtain ⟨N, hN, h1, h2⟩ := hC.hall _ hXC _ hPsub
    have hQsub : mset e R.size Q ⊆ S \ mset e R.size X := fun t ht => by
      obtain ⟨i, hi, h3, rfl⟩ := mem_mset.1 ht
      exact mem_sdiff.2 ⟨h.mem hi, by rw [h.mem_mset_apply hi, (hQX i h3).2]; simp⟩
    -- the two sets of exits meet
    have hmeet : (N ∩ mset e R.size Q).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hc
      have h3 := card_le_card (union_subset hN hQsub)
      rw [card_union_of_disjoint hc, card_mset h] at h3
      rw [card_mset h] at h1
      have h4 := card_sdiff_add_card_eq_card (hC.subset _ hXC)
      have h5 := hC.two_mul_card hXC
      omega
    obtain ⟨t, ht⟩ := hmeet
    obtain ⟨ht1, ht2⟩ := mem_inter.1 ht
    obtain ⟨q, hq, h3, rfl⟩ := mem_mset.1 ht2
    obtain ⟨s, hs, h4⟩ := h2 _ ht1
    obtain ⟨p, hp, h5, rfl⟩ := mem_mset.1 hs
    refine ⟨p, hp, h5, q, hq, h3, lt_ex hX hp hq, ?_⟩
    rw [mset_exchange h hp hq (hPX p h5) (hQX q h3).2]; exact h4
  · -- condition (S)
    rintro X p₁ q₁ p₂ q₂ ⟨hX, hXC⟩ hp₁ hq₁ hp₂ hq₂ b1 b2 b3 b4 hp hq ⟨_, h1⟩ ⟨_, h2⟩ h3
    rw [mset_exchange h hp₁ hq₁ b1 b3] at h1
    rw [mset_exchange h hp₂ hq₂ b2 b4] at h2
    have hd : ∀ {i}, i < R.size → X.testBit i = false → e i ∈ S \ mset e R.size X := fun hi hb =>
      mem_sdiff.2 ⟨h.mem hi, by rw [h.mem_mset_apply hi, hb]; simp⟩
    have hs := hC.seq _ hXC [(e p₁, e q₁), (e p₂, e q₂)]
      (by simpa using fun h' => hp (h.inj hp₁ hp₂ h')) (by simpa using fun h' => hq (h.inj hq₁ hq₂ h'))
      (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨(h.mem_mset_apply hp₁).2 b1, hd hq₁ b3, h1⟩
        · rw [List.mem_singleton.1 hx]; exact ⟨(h.mem_mset_apply hp₂).2 b2, hd hq₂ b4, h2⟩)
      (by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true,
          List.Pairwise.nil, and_true]
        intro h'
        exact h3 ⟨lt_ex hX hp₁ hq₂, by rw [mset_exchange h hp₁ hq₂ b1 b4]; exact h'⟩)
    refine ⟨lt_ex (lt_ex hX hp₁ hq₁) hp₂ hq₂, ?_⟩
    have c1 : ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₁)).testBit p₂ = true := by
      rw [Nat.testBit_or, Nat.testBit_xor, testBit_shiftLeft_one, b2, decide_eq_false hp]; rfl
    have c2 : ((X ^^^ (1 <<< p₁)) ||| (1 <<< q₁)).testBit q₂ = false := by
      have : p₁ ≠ q₂ := by rintro rfl; rw [b1] at b4; cases b4
      rw [Nat.testBit_or, Nat.testBit_xor, testBit_shiftLeft_one, testBit_shiftLeft_one, b4, decide_eq_false hq,
        decide_eq_false this]; rfl
    rw [mset_exchange h hp₂ hq₂ c1 c2, mset_exchange h hp₁ hq₁ b1 b3]
    convert hs using 1
    have n1 : e q₁ ≠ e p₂ := fun h' => by have := h.inj hq₁ hp₂ h'; rw [this, b2] at b3; cases b3
    ext t
    simp only [exch, mem_insert, mem_erase, mem_union, mem_sdiff, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, mem_singleton, not_or]
    constructor
    · rintro (h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩) <;> tauto
    · rintro (⟨h1, h2, h3⟩ | h1 | h1)
      · exact .inr ⟨h3, .inr ⟨h2, h1⟩⟩
      · exact .inr ⟨by rw [h1]; exact n1, .inl h1⟩
      · exact .inl h1
  · intro hl; obtain ⟨X, hX, h1, h2⟩ := hlist hl; exact ⟨X, hX, h1, h2⟩

/-- Labels given by a list without repetitions. -/
theorem labels_of_list {l : List T} (hnd : l.Nodup) (t₀ : T) (hS : l.toFinset = S) :
    Labels (fun i => l.getD i t₀) l.length S := by
  have hget : ∀ i (hi : i < l.length), l.getD i t₀ = l[i] := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  refine ⟨fun i hi j hj h => ?_, ?_⟩
  · have hi : i < l.length := hi
    have hj : j < l.length := hj
    have h : l.getD i t₀ = l.getD j t₀ := h
    rw [hget i hi, hget j hj] at h; exact (hnd.getElem_inj_iff).1 h
  · rw [← hS]
    ext t
    simp only [mem_image, mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, rfl⟩; rw [hget i hi]; exact List.getElem_mem _
    · intro ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
      exact ⟨i, hi, hget i hi⟩

end

/-- The rules for a trail core of rank `r` that violates exchange at distance `d`. -/
noncomputable def exchangeRules (r d : ℕ) : CoreRules where
  size := 2 * r
  family := union (choose (List.range (2 * r)) r)
  list := []
  facts := [full r, (full r) <<< d]
  nons := (List.range d).map fun i => (full r ^^^ 1) ||| (1 <<< (r + i))

load_refutation Core32 "data/core3_2.txt"
load_refutation Core42 "data/core4_2.txt"
load_refutation Core43 "data/core4_3.txt"
load_refutation Core52 "data/core5_2.txt"
load_refutation Core53 "data/core5_3.txt"
load_refutation Core54 "data/core5_4.txt"

theorem core32 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 3 2) φ :=
  CoreModel.not_model (gs := Core32.gens) Core32.refuted (by decide +kernel) (by decide +kernel) φ
theorem core42 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 4 2) φ :=
  CoreModel.not_model (gs := Core42.gens) Core42.refuted (by decide +kernel) (by decide +kernel) φ
theorem core43 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 4 3) φ :=
  CoreModel.not_model (gs := Core43.gens) Core43.refuted (by decide +kernel) (by decide +kernel) φ
theorem core52 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 5 2) φ :=
  CoreModel.not_model (gs := Core52.gens) Core52.refuted (by decide +kernel) (by decide +kernel) φ
theorem core53 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 5 3) φ :=
  CoreModel.not_model (gs := Core53.gens) Core53.refuted (by decide +kernel) (by decide +kernel) φ
theorem core54 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 5 4) φ :=
  CoreModel.not_model (gs := Core54.gens) Core54.refuted (by decide +kernel) (by decide +kernel) φ

/-- **Computation 4.5, main step.** Let `C` be a trail core with members of `r` elements that satisfies the
refuted statements for all distances `2 ≤ d < r`. Then `C` has the basis exchange property. -/
theorem trailCore_exchange_of {T : Type} [DecidableEq T] {S : Finset T} {C : Set (Finset T)} (hC : IsTrailCore S C)
    {r : ℕ} (hr : #S = 2 * r) (hno : ∀ d, 2 ≤ d → d < r → ∀ φ, ¬ CoreModel (exchangeRules r d) φ) {A B : Finset T}
    (hA : A ∈ C) (hB : B ∈ C) {a : T} (ha : a ∈ A \ B) : ∃ b ∈ B \ A, insert b (A.erase a) ∈ C := by
  have cA : #A = r := by have := hC.two_mul_card hA; omega
  have cB : #B = r := by have := hC.two_mul_card hB; omega
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  have hpos : 0 < #(A \ B) := card_pos.2 ⟨a, ha⟩
  have hdr : #(A \ B) ≤ r := by omega
  have hAS := hC.subset A hA
  have hBS := hC.subset B hB
  by_cases hd1 : #(A \ B) = 1
  · -- the sets differ in one element
    obtain ⟨b, hb⟩ := card_eq_one.1 (show #(B \ A) = 1 by omega)
    obtain ⟨a', ha'⟩ := card_eq_one.1 hd1
    refine ⟨b, by rw [hb]; exact mem_singleton_self b, ?_⟩
    convert hB using 1
    ext t
    have h3 := Finset.ext_iff.1 hb t
    have h4 := Finset.ext_iff.1 ha' t
    have h5 := Finset.ext_iff.1 ha' a
    simp only [mem_sdiff, mem_singleton] at h3 h4 h5 ha
    have h6 : a = a' := h5.1 ha
    subst h6
    simp only [mem_insert, mem_erase]; tauto
  by_cases hdr' : #(A \ B) = r
  · -- the sets are complementary
    obtain ⟨Q, hQ, h3, h4⟩ := hC.hall A hA {a} (singleton_subset_iff.2 (mem_sdiff.1 ha).1)
    obtain ⟨q, hq⟩ := card_pos.1 (lt_of_lt_of_le (by simp) h3)
    obtain ⟨p, hp, h5⟩ := h4 q hq
    rw [mem_singleton.1 hp] at h5
    refine ⟨q, ?_, h5⟩
    have h6 : A ∪ B = S := by
      apply eq_of_subset_of_card_le (union_subset hAS hBS)
      have := card_union_add_card_inter A B; omega
    have h7 := mem_sdiff.1 (hQ hq)
    rw [← h6, mem_union] at h7
    exact mem_sdiff.2 ⟨h7.1.resolve_left h7.2, h7.2⟩
  -- the general case
  by_contra hcon
  push Not at hcon
  set d := #(A \ B) with hd
  let l₁ := a :: ((A \ B).erase a).toList
  let l₂ := (A ∩ B).toList
  let l₃ := (B \ A).toList
  let l₄ := (S \ (A ∪ B)).toList
  have n₁ : l₁.length = d := by
    simp only [l₁, List.length_cons, length_toList, card_erase_of_mem ha]; omega
  have n₂ : l₂.length = r - d := by simp only [l₂, length_toList]; omega
  have n₃ : l₃.length = d := by simp only [l₃, length_toList]; omega
  have n₄ : l₄.length = r - d := by
    simp only [l₄, length_toList]
    have h3 := card_sdiff_add_card_eq_card (union_subset hAS hBS)
    have h4 := card_union_add_card_inter A B
    omega
  have m₁ : ∀ t, t ∈ l₁ ↔ t ∈ A \ B := fun t => by
    simp only [l₁, List.mem_cons, mem_toList, mem_erase]
    exact ⟨fun h => h.elim (fun h => h ▸ ha) fun h => h.2, fun h => (em (t = a)).imp id fun h' => ⟨h', h⟩⟩
  have m₂ : ∀ t, t ∈ l₂ ↔ t ∈ A ∩ B := fun t => mem_toList
  have m₃ : ∀ t, t ∈ l₃ ↔ t ∈ B \ A := fun t => mem_toList
  have m₄ : ∀ t, t ∈ l₄ ↔ t ∈ S \ (A ∪ B) := fun t => mem_toList
  let l := l₁ ++ (l₂ ++ (l₃ ++ l₄))
  have hlen : l.length = 2 * r := by simp only [l, List.length_append, n₁, n₂, n₃, n₄]; omega
  have hnd : l.Nodup := by
    simp only [l, List.nodup_append, l₂, l₃, l₄]
    refine ⟨List.nodup_cons.2 ⟨by simp, nodup_toList _⟩, ⟨nodup_toList _, ⟨nodup_toList _, nodup_toList _, ?_⟩, ?_⟩, ?_⟩
    · intro x hx y hy h; subst h
      rw [mem_toList] at hx hy; simp only [mem_sdiff, mem_union] at hx hy; tauto
    · intro x hx y hy h; subst h
      rw [List.mem_append, mem_toList, mem_toList] at hy
      rw [mem_toList] at hx; simp only [mem_sdiff, mem_union, mem_inter] at hx hy; tauto
    · intro x hx y hy h; subst h
      rw [m₁] at hx
      rw [List.mem_append, List.mem_append, mem_toList, mem_toList, mem_toList] at hy
      simp only [mem_sdiff, mem_union, mem_inter] at hx hy; tauto
  have hS : l.toFinset = S := by
    ext t
    simp only [l, List.mem_toFinset, List.mem_append, m₁, m₂, m₃, m₄, mem_sdiff, mem_union, mem_inter]
    have := @hAS t; have := @hBS t; tauto
  have hL := labels_of_list hnd a hS
  rw [hlen] at hL
  set e : ℕ → T := fun i => l.getD i a with he
  have hget : ∀ i (hi : i < l.length), e i = l[i] := fun i hi => by
    simp only [he]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  -- membership in `A` and `B` in terms of the labels
  have e1 : ∀ i < 2 * r, (e i ∈ A ↔ i < r) ∧ (e i ∈ B ↔ d ≤ i ∧ i < d + r) := by
    intro i hi
    have hi' : i < l.length := by rw [hlen]; exact hi
    rw [hget i hi']
    rcases Nat.lt_or_ge i d with h3 | h3
    · have h4 : l[i] ∈ l₁ := by
        simp only [l]; rw [List.getElem_append_left (by omega)]; exact List.getElem_mem _
      rw [m₁, mem_sdiff] at h4
      exact ⟨⟨fun _ => by omega, fun _ => h4.1⟩, ⟨fun h => absurd h h4.2, fun h => by omega⟩⟩
    rcases Nat.lt_or_ge i r with h5 | h5
    · have h4 : l[i] ∈ l₂ := by
        simp only [l]; rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        exact List.getElem_mem _
      rw [m₂, mem_inter] at h4
      exact ⟨⟨fun _ => h5, fun _ => h4.1⟩, ⟨fun _ => by omega, fun _ => h4.2⟩⟩
    rcases Nat.lt_or_ge i (r + d) with h6 | h6
    · have h4 : l[i] ∈ l₃ := by
        simp only [l]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        exact List.getElem_mem _
      rw [m₃, mem_sdiff] at h4
      exact ⟨⟨fun h => absurd h h4.2, fun h => by omega⟩, ⟨fun _ => by omega, fun _ => h4.1⟩⟩
    · have h4 : l[i] ∈ l₄ := by
        simp only [l]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      rw [m₄, mem_sdiff, mem_union] at h4
      exact ⟨⟨fun h => absurd (.inl h) h4.2, fun h => by omega⟩, ⟨fun h => absurd (.inr h) h4.2, fun h => by omega⟩⟩
  have hr0 : 0 < r := by omega
  have pow1 : ∀ X, (∀ i, X.testBit i = true → i < 2 * r) → X < 2 ^ (2 * r) := fun X h => by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    cases h' : X.testBit i
    · rfl
    · have := h i h'; omega
  have b1 : ∀ i, (full r).testBit i = true ↔ i < r := fun i => by rw [full, testBit_full, decide_eq_true_eq]
  have b2 : ∀ i, ((full r) <<< d).testBit i = true ↔ d ≤ i ∧ i < d + r := fun i => by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, b1, decide_eq_true_eq]
    constructor
    · rintro ⟨h3, h4⟩; have h3 : i ≥ d := h3; omega
    · rintro ⟨h3, h4⟩; exact ⟨h3, by omega⟩
  have ofBits : ∀ (X : ℕ) (Y : Finset T), Y ⊆ S → (∀ i < 2 * r, e i ∈ Y ↔ X.testBit i = true) → mset e (2 * r) X = Y := by
    intro X Y hY h3
    ext t
    rw [mem_mset]
    constructor
    · rintro ⟨i, hi, h4, rfl⟩; exact (h3 i hi).2 h4
    · intro ht
      obtain ⟨i, hi, rfl⟩ := hL.exists_lt (hY ht)
      exact ⟨i, hi, (h3 i hi).1 ht, rfl⟩
  refine hno d (by omega) (by omega) _ (hC.model hL (R := exchangeRules r d) (by omega) rfl (fun X hX hXC => ?_)
    (fun h => absurd rfl h) (fun X hX => ?_) fun X hX => ?_)
  · -- the family of all sets with `r` elements
    refine (testBit_union _ _).2 (mem_choose _ _ _ List.nodup_range (fun i hi => ?_) ?_)
    · rw [List.mem_range]
      by_contra hc
      rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))] at hi
      cases hi
    · have h3 := hC.two_mul_card hXC
      rw [card_mset hL] at h3
      have h4 : ∀ l : List ℕ, Masks.fold (fun i r => sel (bit X i) (r + 1) r) 0 l = (l.filter fun i => X.testBit i).length := by
        intro l
        induction l with
        | nil => rfl
        | cons a l ih => rw [Masks.fold_cons, ih, sel_eq, bit_eq, List.filter_cons]; split_ifs <;> simp
      rw [← h4]; change pop (2 * r) X = r; omega
  · rcases (by simpa [exchangeRules] using hX : X = full r ∨ X = (full r) <<< d) with rfl | rfl
    · refine ⟨pow1 _ fun i hi => by have := (b1 i).1 hi; omega, ?_⟩
      rw [ofBits _ A hAS fun i hi => by rw [(e1 i hi).1, b1]]; exact hA
    · refine ⟨pow1 _ fun i hi => by have := (b2 i).1 hi; omega, ?_⟩
      rw [ofBits _ B hBS fun i hi => by rw [(e1 i hi).2, b2]]; exact hB
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hX
    rw [List.mem_range] at hj
    have b3 : ∀ i, ((full r ^^^ 1) ||| (1 <<< (r + j))).testBit i = true ↔ (i < r ∧ i ≠ 0) ∨ i = r + j := by
      intro i
      have h3 : (full r ^^^ 1).testBit i = true ↔ i < r ∧ i ≠ 0 := by
        have h4 : (1 : ℕ) = 1 <<< 0 := rfl
        rw [Nat.testBit_xor, h4, testBit_shiftLeft_one]
        by_cases h5 : 0 = i
        · subst h5; rw [(b1 0).2 hr0]; simp
        · rw [decide_eq_false h5, Bool.xor_false, b1]; exact ⟨fun h => ⟨h, Ne.symm h5⟩, fun h => h.1⟩
      rw [Nat.testBit_or, Bool.or_eq_true, h3, testBit_shiftLeft_one, decide_eq_true_eq, eq_comm (a := r + j)]
    refine ⟨pow1 _ fun i hi => by have := (b3 i).1 hi; omega, ?_⟩
    have hj2 : r + j < 2 * r := by omega
    have h3 : e (r + j) ∈ B \ A := by
      have h4 := e1 _ hj2
      exact mem_sdiff.2 ⟨h4.2.2 (by omega), fun h => by have := h4.1.1 h; omega⟩
    have h0 : e 0 = a := by rw [hget 0 (by omega)]; rfl
    rw [ofBits _ (insert (e (r + j)) (A.erase a)) (insert_subset (hBS (mem_sdiff.1 h3).1) ((erase_subset _ _).trans hAS))
      fun i hi => ?_]
    · exact hcon _ h3
    · rw [b3, mem_insert, mem_erase, (e1 i hi).1]
      have h5 : e i = e (r + j) ↔ i = r + j := ⟨fun h => hL.inj hi hj2 h, fun h => h ▸ rfl⟩
      have h6 : e i ≠ a ↔ i ≠ 0 := by
        rw [← h0]; exact not_congr ⟨fun h => hL.inj hi (by omega : 0 < 2 * r) h, fun h => h ▸ rfl⟩
      rw [h5, h6]; tauto

/-- If all trail cores with members of `r` elements have the exchange property, then they are the base families of
identically self-dual matroids. -/
theorem IsTrailCore.exists_matroid_of {T : Type} [DecidableEq T] {S : Finset T} {C : Set (Finset T)} (hC : IsTrailCore S C)
    {r : ℕ} (hr : #S = 2 * r) (hno : ∀ d, 2 ≤ d → d < r → ∀ φ, ¬ CoreModel (exchangeRules r d) φ) :
    ∃ N : Matroid T, N.E = S ∧ (∀ X : Finset T, N.IsBase X ↔ X ∈ C) ∧ ∀ B, N.IsBase B → N.IsBase (N.E \ B) := by
  have inj : ∀ {X Y : Finset T}, (X : Set T) = Y → X = Y := fun h => by exact_mod_cast h
  let N : Matroid T := Matroid.ofIsBaseOfFinite (E := (S : Set T)) S.finite_toSet (fun B => ∃ X ∈ C, (X : Set T) = B)
    (by obtain ⟨X, hX⟩ := hC.nonempty; exact ⟨X, X, hX, rfl⟩)
    (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ a ha
      obtain ⟨b, hb, h⟩ := trailCore_exchange_of hC hr hno hA hB (a := a) (by exact_mod_cast ha)
      exact ⟨b, by exact_mod_cast hb, _, h, by push_cast; rfl⟩)
    (by rintro _ ⟨A, hA, rfl⟩; exact_mod_cast hC.subset A hA)
  have hE : N.E = S := rfl
  have hB : ∀ B, N.IsBase B ↔ ∃ X ∈ C, (X : Set T) = B := fun B => Iff.rfl
  refine ⟨N, hE, fun X => ?_, fun B h => ?_⟩
  · rw [hB]
    exact ⟨fun ⟨Y, hY, h⟩ => inj h ▸ hY, fun h => ⟨X, h, rfl⟩⟩
  · obtain ⟨X, hX, rfl⟩ := (hB B).1 h
    exact (hB _).2 ⟨S \ X, hC.compl X hX, by rw [hE]; push_cast; rfl⟩

/-- **Computation 4.5**, for `r ≤ 5`: the trail cores with members of `r` elements are the base families of the
identically self-dual matroids of rank `r`. The case `r = 6` is `exists_matroid_of_six`. -/
theorem IsTrailCore.exists_matroid {T : Type} [DecidableEq T] {S : Finset T} {C : Set (Finset T)} (hC : IsTrailCore S C)
    (hr : #S ≤ 10) :
    ∃ N : Matroid T, N.E = S ∧ (∀ X : Finset T, N.IsBase X ↔ X ∈ C) ∧ ∀ B, N.IsBase B → N.IsBase (N.E \ B) := by
  obtain ⟨X, hX⟩ := hC.nonempty
  have h1 := hC.two_mul_card hX
  refine hC.exists_matroid_of (r := #X) h1.symm fun d hd hd' => ?_
  have h2 : #X ≤ 5 := by omega
  generalize #X = r at h2 hd'
  interval_cases r
  · omega
  · omega
  · omega
  · obtain rfl : d = 2 := by omega
    exact core32
  · obtain rfl | rfl : d = 2 ∨ d = 3 := by omega
    exacts [core42, core43]
  · obtain rfl | rfl | rfl : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    exacts [core52, core53, core54]

/-! ### Absence of trail cores -/

/-- The members of the list whose complement is a member. -/
noncomputable def splitList (k : ℕ) (L : List ℕ) : List ℕ :=
  force (union L) fun T => Masks.fold (fun X r => sel (bit T (full k ^^^ X)) (X :: r) r) [] L

theorem mem_splitList {k : ℕ} {L : List ℕ} {X : ℕ} : X ∈ splitList k L ↔ X ∈ L ∧ full k ^^^ X ∈ L := by
  have h : ∀ l : List ℕ, X ∈ Masks.fold (fun X r => sel (bit (union L) (full k ^^^ X)) (X :: r) r) [] l ↔
      X ∈ l ∧ full k ^^^ X ∈ L := by
    intro l
    induction l with
    | nil => simp
    | cons Y l ih =>
      rw [Masks.fold_cons, sel_eq, bit_eq]
      by_cases hY : (union L).testBit (full k ^^^ Y) = true
      · rw [ite_eq_left hY, List.mem_cons, ih, List.mem_cons]
        rw [testBit_union] at hY
        constructor
        · rintro (rfl | h)
          · exact ⟨.inl rfl, hY⟩
          · exact ⟨.inr h.1, h.2⟩
        · rintro ⟨rfl | h, h'⟩
          · exact .inl rfl
          · exact .inr ⟨h, h'⟩
      · rw [ite_eq_right hY, ih, List.mem_cons]
        rw [testBit_union] at hY
        constructor
        · rintro ⟨h, h'⟩; exact ⟨.inr h, h'⟩
        · rintro ⟨rfl | h, h'⟩
          · exact absurd h' hY
          · exact ⟨h, h'⟩
  unfold splitList; rw [force_eq]; exact h L

/-- The rules for a trail core inside the valid splits of a matroid given by a list. -/
noncomputable def splitRules (k : ℕ) (L : List ℕ) : CoreRules := ⟨k, union (splitList k L), splitList k L, [], []⟩

/-- The bases of the matroid contain no trail core on the whole ground set, and in particular the matroid dominates
no identically self-dual matroid on its ground set. -/
def CoreFree {k : ℕ} (M : Matroid (Fin k)) : Prop :=
  (¬ ∃ C, IsTrailCore univ C ∧ ∀ Y ∈ C, M.IsBase ((Y : Finset (Fin k)) : Set (Fin k))) ∧
    ¬ ∃ N : Matroid (Fin k), N.E = Set.univ ∧ (∀ B, N.IsBase B → N.IsBase (N.E \ B)) ∧ ∀ B, N.IsBase B → M.IsBase B

/-- A refutation shows that a matroid given by a list is free of trail cores. -/
theorem no_core_of_refuted {k : ℕ} [NeZero k] {L : List ℕ} (h : listOk k L = true) (hno : ∀ φ, ¬ CoreModel (splitRules k L) φ) :
    CoreFree (listMatroid k L h) := by
  have main : ¬ ∃ C, IsTrailCore univ C ∧ ∀ Y ∈ C, (listMatroid k L h).IsBase ((Y : Finset (Fin k)) : Set (Fin k)) := by
    rintro ⟨C, hC, hsub⟩
    have key : ∀ X < 2 ^ k, mset (lab k) k X ∈ C → X ∈ splitList k L := fun X hX hXC => by
      refine mem_splitList.2 ⟨(listMatroid_isBase h hX).1 (hsub _ hXC), (listMatroid_isBase h (full_xor_lt hX)).1 ?_⟩
      rw [mset_compl]; exact hsub _ (hC.compl _ hXC)
    refine hno _ (hC.model (labels_lab k) (Nat.pos_of_ne_zero (NeZero.ne k)) (R := splitRules k L) rfl
      (fun X hX hXC => (testBit_union _ _).2 (key X hX hXC)) (fun _ => ?_) (fun X hX => absurd hX List.not_mem_nil)
      fun X hX => absurd hX List.not_mem_nil)
    obtain ⟨Y, hY⟩ := hC.nonempty
    obtain ⟨X, hX, rfl⟩ := exists_mask' Y
    exact ⟨X, key X hX hY, hX, hY⟩
  refine ⟨main, ?_⟩
  rintro ⟨N, hE, hsd, hle⟩
  exact main ⟨_, isTrailCore_of_selfDual N univ (by rw [hE, coe_univ]) hsd, fun Y hY => hle _ hY⟩

end Trailcore
