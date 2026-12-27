import Trailcore.Reroute

/-!
# The Kőnig property from a rerouting system, irreducibility and base-orderability

Further tests for matroids of rank `r` with `2 r` elements given by lists.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- Base-orderable matroids: any two bases have a bijection between their differences that exchanges single
elements in both directions. -/
def BaseOrderable {T : Type} [DecidableEq T] (M : Matroid T) : Prop :=
  ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) →
    ∃ φ : T → T, Set.BijOn φ (B \ B' : Finset T) (B' \ B : Finset T) ∧
      ∀ x ∈ B \ B', M.IsBase (insert (φ x) (B.erase x) : Finset T) ∧ M.IsBase (insert x (B'.erase (φ x)) : Finset T)

variable {k : ℕ} [NeZero k] {L : List ℕ}

/-- If all block minors with nonempty contraction set are reducible and the bases contain a rerouting system
on the whole ground set, the matroid is reroutable. -/
theorem reroutable_of_full (h : listOk k L = true) {r : ℕ} (hk : k = 2 * r)
    (hr : allB (fun X => (pop k X).beq r) L = true) (hm : minorsOk k r L = true) {C : Set (Finset (Fin k))}
    (hC : IsRerouting univ C) (hsub : ∀ Y ∈ C, (listMatroid k L h).IsBase (Y : Set (Fin k))) :
    Reroutable (listMatroid k L h) := by
  have hr' : ∀ X ∈ L, pop k X = r := fun X hX => Nat.eq_of_beq_eq_true (allB_iff.1 hr X hX)
  have card : ∀ {B : Finset (Fin k)}, (listMatroid k L h).IsBase (B : Set (Fin k)) → #B = r := fun {B} hB => by
    obtain ⟨X, hX, rfl⟩ := exists_mask' B
    rw [card_mset_lab]; exact hr' X ((listMatroid_isBase h hX).1 hB)
  intro B B' hB hB'
  by_cases hne : (B ∩ B').Nonempty
  · obtain ⟨σ, h1, h2, h3, h4⟩ := proper_of_ok h hr' hm hB hB' hne
    refine ⟨_, ?_, isRerouting_of_pairing _ σ h1 h2 h3⟩
    rintro X ⟨h5, h6⟩
    exact h4 X h5 h6
  · rw [not_nonempty_iff_eq_empty] at hne
    have h1 : B ∪ B' = univ := by
      apply eq_univ_of_card
      rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hne), card hB, card hB', Fintype.card_fin]; omega
    have h2 : symmDiff B B' = univ := by
      ext t
      have h3 := Finset.ext_iff.1 h1 t
      have h4 := Finset.ext_iff.1 hne t
      simp only [mem_union, mem_univ, iff_true, mem_inter, notMem_empty, iff_false, mem_symmDiff] at h3 h4 ⊢
      tauto
    refine ⟨C, fun Y hY => ?_, by rw [h2]; exact hC⟩
    refine ⟨by rw [h2]; exact subset_univ _, ?_, ?_⟩
    · rw [hne, empty_union]; exact hsub Y hY
    · rw [hne, empty_union, h2]; exact hsub _ (hC.compl Y hY)

/-! ### Irreducibility -/

/-- For every pairing of the elements `rem` some partial transversal in `ts` extends to a set that satisfies the
test `leaf`. -/
noncomputable def hitOk (leaf : ℕ → Bool) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | n + 1, rem, ts => List.rec (anyB leaf ts)
      (fun a rest _ => allB (fun b =>
        hitOk leaf n (rest.erase b) (Masks.fold (fun t r => (t ||| (1 <<< a)) :: (t ||| (1 <<< b)) :: r) [] ts)) rest) rem

/-- Every pairing has a transversal that is not in the family with characteristic number `T` or whose complement is
not. -/
noncomputable def irrOk (k T : ℕ) : ℕ → List ℕ → List ℕ → Bool := hitOk fun t => sel (bit T t) (!bit T (full k ^^^ t)) true

theorem hitOk_sound {leaf : ℕ → Bool} (σ : ℕ → ℕ) : ∀ (n : ℕ) (rem ts : List ℕ), hitOk leaf n rem ts = true → rem.Nodup →
    (∀ i ∈ rem, σ i ∈ rem ∧ σ (σ i) = i ∧ σ i ≠ i) → ∃ t ∈ ts, ∃ X : ℕ, (∀ i, X.testBit i = true → i ∈ rem) ∧
      (∀ i ∈ rem, (X.testBit i = true ↔ X.testBit (σ i) = false)) ∧
      leaf (t ||| X) = true
  | 0, _, _, h, _, _ => by cases h
  | n + 1, [], ts, h, _, _ => by
    obtain ⟨t, ht, h1⟩ := anyB_iff.1 (show anyB leaf ts = true from h)
    refine ⟨t, ht, 0, fun i hi => by simp at hi, fun i hi => absurd hi List.not_mem_nil, ?_⟩
    rw [Nat.or_zero]; exact h1
  | n + 1, a :: rest, ts, h, hnd, hσ => by
    have h : allB (fun b => hitOk leaf n (rest.erase b)
      (Masks.fold (fun t r => (t ||| (1 <<< a)) :: (t ||| (1 <<< b)) :: r) [] ts)) rest = true := h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    obtain ⟨ha1, ha2, ha3⟩ := hσ a List.mem_cons_self
    have hb : σ a ∈ rest := (List.mem_cons.1 ha1).resolve_left ha3
    have mem : ∀ i, i ∈ rest.erase (σ a) ↔ i ≠ σ a ∧ i ∈ rest := fun i => h2.mem_erase_iff
    obtain ⟨t, ht, X, hX1, hX2, hX3⟩ := hitOk_sound σ n _ _ (allB_iff.1 h _ hb) (h2.erase _) (fun i hi => by
      obtain ⟨h3, h4⟩ := (mem i).1 hi
      obtain ⟨h5, h6, h7⟩ := hσ i (List.mem_cons_of_mem _ h4)
      have h8 : i ≠ a := fun h => h1 (h ▸ h4)
      refine ⟨(mem _).2 ⟨fun h => h8 (by rw [← h6, h, ha2]), (List.mem_cons.1 h5).resolve_left fun h => ?_⟩, h6, h7⟩
      exact h3 (by rw [← h6, h]))
    have hts : ∀ l : List ℕ, t ∈ Masks.fold (fun t r => (t ||| (1 <<< a)) :: (t ||| (1 <<< σ a)) :: r) [] l →
        ∃ t₀ ∈ l, t = t₀ ||| (1 <<< a) ∨ t = t₀ ||| (1 <<< σ a) := by
      intro l
      induction l with
      | nil => intro h; exact absurd h List.not_mem_nil
      | cons t₀ l ih =>
        intro h
        rw [Masks.fold_cons] at h
        rcases List.mem_cons.1 h with h | h
        · exact ⟨t₀, List.mem_cons_self, .inl h⟩
        · rcases List.mem_cons.1 h with h | h
          · exact ⟨t₀, List.mem_cons_self, .inr h⟩
          · obtain ⟨t₁, h3, h4⟩ := ih h; exact ⟨t₁, List.mem_cons_of_mem _ h3, h4⟩
    -- add the chosen element of the first pair
    have fin : ∀ c d, ((c = a ∧ d = σ a) ∨ (c = σ a ∧ d = a)) → ∀ t₀ ∈ ts, t = t₀ ||| (1 <<< c) → ∃ t ∈ ts, ∃ X : ℕ,
        (∀ i, X.testBit i = true → i ∈ a :: rest) ∧
        (∀ i ∈ a :: rest, (X.testBit i = true ↔ X.testBit (σ i) = false)) ∧
        leaf (t ||| X) = true := by
      intro c d hcd t₀ ht₀ e
      have bitX : ∀ i, ((1 <<< c) ||| X).testBit i = true ↔ c = i ∨ X.testBit i = true := fun i => by
        rw [Nat.testBit_or, testBit_shiftLeft_one, Bool.or_eq_true, decide_eq_true_eq]
      have hcσ : σ c = d ∧ σ d = c ∧ c ≠ d := by
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, ha2, ha3.symm⟩
        · exact ⟨ha2, rfl, ha3⟩
      have hXd : X.testBit d = false := by
        cases h : X.testBit d
        · rfl
        · have := (mem d).1 (hX1 d h)
          rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl this.1
          · exact absurd this.2 h1
      have hin : ∀ i ∈ a :: rest, i = c ∨ i = d ∨ i ∈ rest.erase (σ a) := by
        intro i hi
        rw [mem]
        rcases List.mem_cons.1 hi with rfl | hi
        · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        · by_cases h : i = σ a
          · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          · tauto
      refine ⟨t₀, ht₀, (1 <<< c) ||| X, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rcases (bitX i).1 hi with rfl | hi
        · rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact List.mem_cons_self
          · exact ha1
        · exact List.mem_cons_of_mem _ ((mem i).1 (hX1 i hi)).2
      · rw [bitX, ← Bool.not_eq_true, bitX]
        rcases hin i hi with rfl | rfl | hi'
        · rw [hcσ.1]
          simp only [true_or, true_iff, not_or]
          exact ⟨hcσ.2.2, by rw [hXd]; simp⟩
        · rw [hcσ.2.1]
          simp only [hXd, true_or, not_true, iff_false, not_or]
          exact ⟨hcσ.2.2, by simp⟩
        · have h3 : c ≠ i := by
            rintro rfl
            have := (mem c).1 hi'
            rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h1 this.2
            · exact this.1 rfl
          have h4 : c ≠ σ i := fun h => by
            obtain ⟨_, h6, _⟩ := hσ i hi
            have : i = d := by rw [← h6, ← h, hcσ.1]
            subst this
            have := (mem i).1 hi'
            rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact this.1 rfl
            · exact h1 this.2
          have := hX2 i hi'
          rw [← Bool.not_eq_true] at this
          simp only [h3, h4, false_or]; exact this
      · rw [← Nat.or_assoc, ← e]; exact hX3
    obtain ⟨t₀, ht₀, e | e⟩ := hts ts ht
    · exact fin a (σ a) (.inl ⟨rfl, rfl⟩) t₀ ht₀ e
    · exact fin (σ a) a (.inr ⟨rfl, rfl⟩) t₀ ht₀ e

/-- A basis whose complement is a basis and the test `irrOk` show that the matroid is not strongly base
reorderable. -/
theorem not_sbro_of_ok (h : listOk k L = true) {A n : ℕ} (hA : A ∈ L) (hA' : full k ^^^ A ∈ L)
    (hi : irrOk k (union L) n (List.range k) [0] = true) : ¬ SBRO (listMatroid k L h) := by
  rw [sbro_iff_reducible]
  intro hR
  have hlt := (listOk_iff h).2.1 A hA
  have hB : (listMatroid k L h).IsBase (mset (lab k) k A : Set (Fin k)) := (listMatroid_isBase h hlt).2 hA
  have hB' : (listMatroid k L h).IsBase ((univ \ mset (lab k) k A : Finset (Fin k)) : Set (Fin k)) := by
    rw [← mset_compl]; exact (listMatroid_isBase h (full_xor_lt hlt)).2 hA'
  obtain ⟨σ, h1, h2, h3, h4⟩ := hR _ _ hB hB'
  rw [symmDiff_compl] at h1 h2 h3 h4
  have hl : ∀ i (hi : i < k), lab k i = ⟨i, hi⟩ := fun i hi => Fin.ext (Nat.mod_eq_of_lt hi)
  let τ : ℕ → ℕ := fun i => (σ (lab k i) : Fin k)
  have hτ : ∀ i, lab k (τ i) = σ (lab k i) := fun i => hl _ (σ (lab k i)).2
  obtain ⟨t, ht, X, hX1, hX2, hX3⟩ := hitOk_sound τ n _ _ hi List.nodup_range fun i hi => by
    have hi := List.mem_range.1 hi
    refine ⟨List.mem_range.2 (σ (lab k i)).2, ?_, fun h => ?_⟩
    · change ((σ (lab k (τ i)) : Fin k) : ℕ) = i
      rw [hτ, h2 _ (mem_univ _), hl i hi]
    · exact h3 (lab k i) (mem_univ _) (Fin.ext ((show ((σ (lab k i) : Fin k) : ℕ) = i from h).trans (by rw [hl i hi])))
  rw [List.mem_singleton.1 ht, Nat.zero_or, sel_eq, bit_eq, bit_eq] at hX3
  have hXk : X < 2 ^ k := Nat.lt_pow_two_of_testBit _ fun i hi => by
    cases h : X.testBit i
    · rfl
    · have := List.mem_range.1 (hX1 i h); omega
  obtain ⟨_, h5, h6⟩ := h4 (mset (lab k) k X) (subset_univ _) fun p _ => by
    obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ p)
    rw [← hτ, (labels_lab k).mem_mset_apply hi, (labels_lab k).mem_mset_apply (σ (lab k i)).2,
      hX2 i (List.mem_range.2 hi), Bool.not_eq_true]
  have h0 : mset (lab k) k A ∩ (univ \ mset (lab k) k A) = ∅ := by ext t; simp
  rw [h0, empty_union] at h5 h6
  rw [symmDiff_compl, ← mset_compl] at h6
  have h7 := (testBit_union _ _).2 ((listMatroid_isBase h hXk).1 h5)
  have h8 := (testBit_union _ _).2 ((listMatroid_isBase h (full_xor_lt hXk)).1 h6)
  rw [h7, h8] at hX3
  exact absurd hX3 (by simp)

/-- A pairing of the ground set of a block with two complementary bases is universally invalid if no valid split is
a transversal. The test shows that there is none. -/
theorem no_invalid_of_ok (h : listOk k L = true) {n : ℕ}
    (hi : hitOk (fun t => sel (bit (union L) t) (bit (union L) (full k ^^^ t)) false) n (List.range k) [0] = true)
    (σ : Fin k → Fin k) (h2 : ∀ p, σ (σ p) = p) (h3 : ∀ p, σ p ≠ p) : ∃ Y : Finset (Fin k),
      (listMatroid k L h).IsBase (Y : Set (Fin k)) ∧ (listMatroid k L h).IsBase ((univ \ Y : Finset (Fin k)) : Set (Fin k)) ∧
      ∀ p, (p ∈ Y ↔ σ p ∉ Y) := by
  have hl : ∀ i (hi : i < k), lab k i = ⟨i, hi⟩ := fun i hi => Fin.ext (Nat.mod_eq_of_lt hi)
  let τ : ℕ → ℕ := fun i => (σ (lab k i) : Fin k)
  have hτ : ∀ i, lab k (τ i) = σ (lab k i) := fun i => hl _ (σ (lab k i)).2
  obtain ⟨t, ht, X, hX1, hX2, hX3⟩ := hitOk_sound τ n _ _ hi List.nodup_range fun i hi => by
    have hi := List.mem_range.1 hi
    refine ⟨List.mem_range.2 (σ (lab k i)).2, ?_, fun h => ?_⟩
    · change ((σ (lab k (τ i)) : Fin k) : ℕ) = i
      rw [hτ, h2, hl i hi]
    · exact h3 (lab k i) (Fin.ext ((show ((σ (lab k i) : Fin k) : ℕ) = i from h).trans (by rw [hl i hi])))
  rw [List.mem_singleton.1 ht, Nat.zero_or, and_sel, bit_eq, bit_eq, testBit_union, testBit_union] at hX3
  have hXk := (listOk_iff h).2.1 X hX3.1
  refine ⟨mset (lab k) k X, (listMatroid_isBase h hXk).2 hX3.1, ?_, fun p => ?_⟩
  · rw [← mset_compl]; exact (listMatroid_isBase h (full_xor_lt hXk)).2 hX3.2
  · obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ p)
    rw [← hτ, (labels_lab k).mem_mset_apply hi, (labels_lab k).mem_mset_apply (σ (lab k i)).2,
      hX2 i (List.mem_range.2 hi), Bool.not_eq_true]

/-! ### Base-orderability -/

/-- A matching between the elements `rem` of `A` and the elements `out` of `B` such that both exchanges give
members of the family with characteristic number `T`. -/
noncomputable def matchOk (T A B : ℕ) (rem : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun a _ r out => force (A ^^^ (1 <<< a)) fun A' => anyB (fun b =>
      sel (bit T (A' ||| (1 <<< b))) (sel (bit T ((B ^^^ (1 <<< b)) ||| (1 <<< a))) (r (out.erase b)) false) false) out) rem

/-- The test for base-orderability, for pairs with the first basis in a part `P` of the list. -/
noncomputable def orderablePart (k : ℕ) (L P : List ℕ) : Bool :=
  force (union L) fun T => allB (fun A => allB (fun B => sel (A.ble B) true
    (matchOk T A B (elems k (A ^^^ (A &&& B))) (elems k (B ^^^ (B &&& A))))) L) P

/-- The test for base-orderability. -/
noncomputable def orderableOk (k : ℕ) (L : List ℕ) : Bool := orderablePart k L L

omit [NeZero k] in
/-- The test can be divided into parts. -/
theorem orderableOk_of_parts {n : ℕ} (h : ∀ i < n, orderablePart k L ((L.drop (24 * i)).take 24) = true)
    (hn : L.length ≤ 24 * n) : orderableOk k L = true := by
  unfold orderableOk orderablePart
  rw [force_eq]
  refine allB_iff.2 fun A hA => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hA
  have h1 := h (j / 24) (by omega)
  unfold orderablePart at h1
  rw [force_eq] at h1
  refine allB_iff.1 h1 _ (List.mem_iff_getElem.2 ⟨j % 24, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]; congr 1; omega

theorem matchOk_sound {T A B : ℕ} : ∀ (rem out : List ℕ), matchOk T A B rem out = true → rem.Nodup → out.Nodup →
    ∃ φ : ℕ → ℕ, (∀ a ∈ rem, φ a ∈ out) ∧ (∀ a ∈ rem, ∀ a' ∈ rem, φ a = φ a' → a = a') ∧
      ∀ a ∈ rem, T.testBit ((A ^^^ (1 <<< a)) ||| (1 <<< φ a)) = true ∧ T.testBit ((B ^^^ (1 <<< φ a)) ||| (1 <<< a)) = true
  | [], _, _, _, _ => ⟨id, fun a ha => absurd ha List.not_mem_nil, fun a ha => absurd ha List.not_mem_nil,
      fun a ha => absurd ha List.not_mem_nil⟩
  | a :: rem, out, h, hnd, hout => by
    change (force (A ^^^ (1 <<< a)) fun A' => anyB (fun b =>
      sel (bit T (A' ||| (1 <<< b))) (sel (bit T ((B ^^^ (1 <<< b)) ||| (1 <<< a))) (matchOk T A B rem (out.erase b)) false)
        false) out) = true at h
    rw [force_eq] at h
    obtain ⟨b, hb, h1⟩ := anyB_iff.1 h
    rw [and_sel, and_sel, bit_eq, bit_eq] at h1
    obtain ⟨h2, h3⟩ := List.nodup_cons.1 hnd
    obtain ⟨φ, p1, p2, p3⟩ := matchOk_sound rem _ h1.2.2 h3 (hout.erase _)
    have hne : ∀ a' ∈ rem, a' ≠ a := fun a' h h' => h2 (h' ▸ h)
    refine ⟨fun i => if i = a then b else φ i, fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩
    · by_cases h4 : i = a
      · simp only [h4, ite_true]; exact hb
      · simp only [h4, ite_false]
        exact List.mem_of_mem_erase (p1 i ((List.mem_cons.1 hi).resolve_left h4))
    · by_cases h4 : i = a <;> by_cases h5 : j = a
      · rw [h4, h5]
      · simp only [h4, h5, ite_true, ite_false] at hij
        exact absurd hij.symm (hout.mem_erase_iff.1 (p1 j ((List.mem_cons.1 hj).resolve_left h5))).1
      · simp only [h4, h5, ite_true, ite_false] at hij
        exact absurd hij (hout.mem_erase_iff.1 (p1 i ((List.mem_cons.1 hi).resolve_left h4))).1
      · simp only [h4, h5, ite_false] at hij
        exact p2 i ((List.mem_cons.1 hi).resolve_left h4) j ((List.mem_cons.1 hj).resolve_left h5) hij
    · by_cases h4 : i = a
      · subst h4; simp only [ite_true]; exact ⟨h1.1, h1.2.1⟩
      · simp only [h4, ite_false]; exact p3 i ((List.mem_cons.1 hi).resolve_left h4)

theorem baseOrderable_of_ok (h : listOk k L = true) (ho : orderableOk k L = true) : BaseOrderable (listMatroid k L h) := by
  unfold orderableOk orderablePart at ho
  rw [force_eq] at ho
  have mem := fun {X i : ℕ} (hi : i < k) => (labels_lab k).mem_mset_apply (X := X) hi
  have hinj := (labels_lab k).inj
  -- one direction is enough
  have main : ∀ A ∈ L, ∀ B ∈ L, A < B → ∃ φ : Fin k → Fin k,
      Set.BijOn φ (mset (lab k) k A \ mset (lab k) k B : Finset (Fin k)) (mset (lab k) k B \ mset (lab k) k A : Finset (Fin k)) ∧
      ∀ x ∈ mset (lab k) k A \ mset (lab k) k B,
        (listMatroid k L h).IsBase (insert (φ x) ((mset (lab k) k A).erase x) : Finset (Fin k)) ∧
        (listMatroid k L h).IsBase (insert x ((mset (lab k) k B).erase (φ x)) : Finset (Fin k)) := by
    intro A hA B hB hAB
    have h1 := allB_iff.1 (allB_iff.1 ho B hB) A hA
    have h1' := allB_iff.1 (allB_iff.1 ho A hA) B hB
    have hAk := (listOk_iff h).2.1 A hA
    have hBk := (listOk_iff h).2.1 B hB
    have h2 : ¬ B.ble A = true := fun h' => absurd (Nat.le_of_ble_eq_true h') (not_le.2 hAB)
    rw [sel_eq, ite_eq_right h2] at h1
    have nd : ∀ S, (elems k S).Nodup := fun S => by rw [elems_eq]; exact List.nodup_range.filter _
    obtain ⟨φ, p1, p2, p3⟩ := matchOk_sound _ _ h1 (nd _) (nd _)
    have me : ∀ {X Y i : ℕ}, i ∈ elems k (X ^^^ (X &&& Y)) ↔ i < k ∧ X.testBit i = true ∧ Y.testBit i = false := by
      intro X Y i; rw [mem_elems, testBit_diff]; simp
    -- the inverse of the matching from `B` to `A`
    have hcard : (elems k (B ^^^ (B &&& A))).length = (elems k (A ^^^ (A &&& B))).length := by
      have cd : ∀ {X Y : ℕ}, (elems k (X ^^^ (X &&& Y))).length = #(mset (lab k) k X \ mset (lab k) k Y) := by
        intro X Y
        rw [← List.toFinset_card_of_nodup (nd _), ← card_image_of_injOn (f := lab k) (fun i hi j hj h' =>
          hinj (me.1 (List.mem_toFinset.1 hi)).1 (me.1 (List.mem_toFinset.1 hj)).1 h')]
        congr 1
        ext t
        obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
        rw [mem_image, mem_sdiff, mem hi, mem hi]
        simp only [List.mem_toFinset, me]
        constructor
        · rintro ⟨j, ⟨hj, h3, h4⟩, e⟩; rw [← hinj hj hi e]; exact ⟨h3, by rw [h4]; simp⟩
        · rintro ⟨h3, h4⟩; exact ⟨i, ⟨hi, h3, by simpa using h4⟩, rfl⟩
      have h0 : #(mset (lab k) k A) = #(mset (lab k) k B) := by
        have := ((listMatroid_isBase h hAk).2 hA).ncard_eq_ncard_of_isBase ((listMatroid_isBase h hBk).2 hB)
        rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
      have h3 := card_sdiff_add_card_inter (mset (lab k) k A) (mset (lab k) k B)
      have h4 := card_sdiff_add_card_inter (mset (lab k) k B) (mset (lab k) k A)
      rw [inter_comm] at h4
      rw [cd, cd]; omega
    have hsurj : ∀ a ∈ elems k (A ^^^ (A &&& B)), ∃ b ∈ elems k (B ^^^ (B &&& A)), φ b = a := by
      have h3 : ((elems k (B ^^^ (B &&& A))).map φ).toFinset = (elems k (A ^^^ (A &&& B))).toFinset := by
        apply eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
          exact List.mem_toFinset.2 (p1 b hb)
        · rw [List.toFinset_card_of_nodup (nd _), List.toFinset_card_of_nodup ((nd _).map_on fun a ha b hb h' => p2 a ha b hb h'),
            List.length_map, hcard]
      intro a ha
      obtain ⟨b, hb, e⟩ := List.mem_map.1 (List.mem_toFinset.1 (h3 ▸ List.mem_toFinset.2 ha))
      exact ⟨b, hb, e⟩
    choose! ψ hψ1 hψ2 using hsurj
    have ins : ∀ {X x y : ℕ}, X < 2 ^ k → x < k → y < k → X.testBit x = true → X.testBit y = false →
        (insert (lab k y) ((mset (lab k) k X).erase (lab k x)) : Finset (Fin k)) = mset (lab k) k ((X ^^^ (1 <<< x)) ||| (1 <<< y)) := by
      intro X x y _ hx hy hXx hXy
      ext t
      obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
      rw [mem_insert, mem_erase, mem hi, mem hi, Nat.testBit_or, Nat.testBit_xor, testBit_shiftLeft_one, testBit_shiftLeft_one,
        Bool.or_eq_true, decide_eq_true_eq]
      have e1 : lab k i = lab k y ↔ y = i := ⟨fun h => (hinj hi hy h).symm, fun h => h ▸ rfl⟩
      have e2 : lab k i ≠ lab k x ↔ x ≠ i := not_congr ⟨fun h => (hinj hi hx h).symm, fun h => h ▸ rfl⟩
      rw [e1, e2]
      by_cases h3 : x = i
      · subst h3; simp [hXx]
      · simp [h3]; tauto
    have ltk : ∀ {X x y : ℕ}, X < 2 ^ k → x < k → y < k → (X ^^^ (1 <<< x)) ||| (1 <<< y) < 2 ^ k := fun hX hx hy =>
      Nat.or_lt_two_pow (Nat.xor_lt_two_pow hX (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hx))
        (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hy)
    have val : ∀ i < k, ((lab k i : Fin k) : ℕ) = i := fun i hi => Nat.mod_eq_of_lt hi
    have md : ∀ {X Y : ℕ} {t : Fin k}, t ∈ mset (lab k) k X \ mset (lab k) k Y ↔ (t : ℕ) ∈ elems k (X ^^^ (X &&& Y)) := by
      intro X Y t
      obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
      rw [mem_sdiff, mem hi, mem hi, val i hi, me]; simp [hi]
    refine ⟨fun t => lab k (ψ t), ⟨fun t ht => ?_, fun t ht t' ht' h' => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩
    · have h3 := hψ1 _ (md.1 (mem_coe.1 ht))
      exact mem_coe.2 (md.2 (by rw [val _ (me.1 h3).1]; exact h3))
    · have h3 := md.1 (mem_coe.1 ht); have h4 := md.1 (mem_coe.1 ht')
      have := hinj (me.1 (hψ1 _ h3)).1 (me.1 (hψ1 _ h4)).1 h'
      apply Fin.ext; rw [← hψ2 _ h3, this, hψ2 _ h4]
    · have h3 := md.1 (mem_coe.1 ht)
      have h4 := p1 _ h3
      refine ⟨lab k (φ t), mem_coe.2 (md.2 (by rw [val _ (me.1 h4).1]; exact h4)), ?_⟩
      apply Fin.ext
      simp only
      rw [val _ (me.1 h4).1, val _ (me.1 (hψ1 _ h4)).1]
      exact p2 _ (hψ1 _ h4) _ h3 (hψ2 _ h4)
    · have h3 := md.1 ht
      have h4 := hψ1 _ h3
      have h5 := me.1 h3
      have h6 := me.1 h4
      obtain ⟨h7, h8⟩ := p3 _ h4
      rw [hψ2 _ h3] at h7 h8
      have et : lab k (t : ℕ) = t := Fin.ext (val _ t.2)
      constructor
      · have := ins hAk h5.1 h6.1 h5.2.1 h6.2.2
        rw [et] at this
        rw [this, listMatroid_isBase h (ltk hAk h5.1 h6.1)]; exact (testBit_union _ _).1 h8
      · have := ins hBk h6.1 h5.1 h6.2.1 h5.2.2
        rw [et] at this
        rw [this, listMatroid_isBase h (ltk hBk h6.1 h5.1)]; exact (testBit_union _ _).1 h7
  intro B B' hB hB'
  obtain ⟨X, hX, rfl⟩ := exists_mask' B
  obtain ⟨Y, hY, rfl⟩ := exists_mask' B'
  have hXL := (listMatroid_isBase h hX).1 hB
  have hYL := (listMatroid_isBase h hY).1 hB'
  rcases lt_trichotomy X Y with hlt | rfl | hlt
  · exact main X hXL Y hYL hlt
  · exact ⟨id, by simp, by simp⟩
  · -- the inverse of the bijection in the other direction
    obtain ⟨φ, h1, h2⟩ := main Y hYL X hXL hlt
    let ψ := Function.invFunOn φ (mset (lab k) k Y \ mset (lab k) k X : Finset (Fin k))
    have h3 : Set.BijOn ψ (mset (lab k) k X \ mset (lab k) k Y : Finset (Fin k)) (mset (lab k) k Y \ mset (lab k) k X : Finset (Fin k)) :=
      Set.BijOn.symm ⟨h1.surjOn.rightInvOn_invFunOn, h1.injOn.leftInvOn_invFunOn⟩ h1
    refine ⟨ψ, h3, fun x hx => ?_⟩
    have h4 : ψ x ∈ mset (lab k) k Y \ mset (lab k) k X := mem_coe.1 (h3.mapsTo (mem_coe.2 hx))
    have h5 : φ (ψ x) = x := Function.invFunOn_eq (h1.surjOn (mem_coe.2 hx))
    obtain ⟨h6, h7⟩ := h2 _ h4
    rw [h5] at h6 h7
    exact ⟨h7, h6⟩

end Trailcore
