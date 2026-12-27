import Trailcore.SmallRank
import Trailcore.Obstruction
import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Tests for matroids given by lists

Tests, evaluated by the kernel, for properties of matroids `listMatroid k L`: circuits and connectedness,
failure of the Kőnig property, irreducibility, and reducibility of block minors.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

variable {k : ℕ} [NeZero k] {L : List ℕ}

/-- All members of a list satisfy a test. -/
noncomputable def allB {α : Type} (c : α → Bool) (l : List α) : Bool := Masks.fold (fun a r => sel (c a) r false) true l
/-- Some member of a list satisfies a test. -/
noncomputable def anyB {α : Type} (c : α → Bool) (l : List α) : Bool := Masks.fold (fun a r => sel (c a) true r) false l

theorem allB_iff {α : Type} {c : α → Bool} {l : List α} : allB c l = true ↔ ∀ a ∈ l, c a = true := by
  unfold allB; rw [fold_and]; simp

theorem anyB_iff {α : Type} {c : α → Bool} {l : List α} : anyB c l = true ↔ ∃ a ∈ l, c a = true := by
  unfold anyB
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Masks.fold_cons, sel_eq]
    by_cases h : c a = true
    · rw [ite_eq_left h]; simp [h]
    · rw [ite_eq_right h, ih]; simp [h]

theorem and_sel {a b : Bool} : sel a b false = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp

/-- The number of the full set. -/
def full (k : ℕ) : ℕ := (1 <<< k) - 1

theorem full_xor_testBit {k X i : ℕ} (hi : i < k) : (full k ^^^ X).testBit i = !(X.testBit i) := by
  rw [Nat.testBit_xor, full, testBit_full, decide_eq_true hi, Bool.true_xor]

theorem full_xor_lt {k X : ℕ} (hX : X < 2 ^ k) : full k ^^^ X < 2 ^ k := by
  refine Nat.xor_lt_two_pow ?_ hX
  unfold full; rw [Nat.one_shiftLeft]; have := Nat.two_pow_pos k; omega

theorem mset_compl (X : ℕ) : mset (lab k) k (full k ^^^ X) = univ \ mset (lab k) k X := by
  ext t
  obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
  rw [(labels_lab k).mem_mset_apply hi, full_xor_testBit hi, mem_sdiff, (labels_lab k).mem_mset_apply hi]
  cases X.testBit i <;> simp

theorem exists_mask' (Y : Finset (Fin k)) : ∃ X < 2 ^ k, mset (lab k) k X = Y :=
  (labels_lab k).exists_mask Y (subset_univ _)

theorem mset_subset_iff {X Y : ℕ} (hX : X < 2 ^ k) : mset (lab k) k X ⊆ mset (lab k) k Y ↔ X &&& Y = X := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · cases h1 : X.testBit i
      · rfl
      · rw [((labels_lab k).mem_mset_apply hi).1 (h (((labels_lab k).mem_mset_apply hi).2 h1))]; rfl
    · rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]; rfl
  · intro h t ht
    obtain ⟨i, hi, h1, rfl⟩ := mem_mset.1 ht
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at h1
    exact ((labels_lab k).mem_mset_apply hi).2 h1.2

theorem listMatroid_indep (h : listOk k L = true) {X : ℕ} (hX : X < 2 ^ k) :
    (listMatroid k L h).Indep (mset (lab k) k X : Set (Fin k)) ↔ ∃ Y ∈ L, X &&& Y = X := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B, ⟨Y, hY, rfl⟩, h'⟩
    exact ⟨Y, hY, (mset_subset_iff hX).1 (coe_subset.1 h')⟩
  · rintro ⟨Y, hY, h'⟩
    exact ⟨_, ⟨Y, hY, rfl⟩, coe_subset.2 ((mset_subset_iff hX).2 h')⟩

/-! ### Circuits and connectedness -/

/-- `C` is a circuit. -/
noncomputable def circuitOk (k : ℕ) (L : List ℕ) (C : ℕ) : Bool :=
  sel (C.blt (2 ^ k)) (sel (allB (fun Y => !((C &&& Y).beq C)) L)
    (allB (fun a => sel (bit C a) (force (C ^^^ (1 <<< a)) fun D => anyB (fun Y => (D &&& Y).beq D) L) true)
      (List.range k)) false) false

theorem isCircuit_of_ok (h : listOk k L = true) {C : ℕ} (hC : circuitOk k L C = true) :
    (listMatroid k L h).IsCircuit (mset (lab k) k C : Set (Fin k)) := by
  unfold circuitOk at hC
  rw [and_sel, and_sel] at hC
  obtain ⟨h1, h2, h3⟩ := hC
  have hlt := lt_of_blt h1
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · rw [Matroid.dep_iff]
    refine ⟨fun hi => ?_, by simp⟩
    obtain ⟨Y, hY, h4⟩ := (listMatroid_indep h hlt).1 hi
    have := allB_iff.1 h2 Y hY
    rw [h4] at this; simp at this
  · intro t ht
    obtain ⟨a, ha, h4, rfl⟩ := mem_mset.1 (mem_coe.1 ht)
    have h5 := allB_iff.1 h3 a (List.mem_range.2 ha)
    rw [sel_eq, bit_eq, ite_eq_left h4, force_eq] at h5
    obtain ⟨Y, hY, h6⟩ := anyB_iff.1 h5
    have h6 := Nat.eq_of_beq_eq_true h6
    have hbit : ∀ i, (C ^^^ (1 <<< a)).testBit i = true ↔ C.testBit i = true ∧ i ≠ a := by
      intro i
      rw [Nat.testBit_xor, testBit_shiftLeft_one]
      by_cases h : a = i
      · subst h; simp [h4]
      · simp [h, Ne.symm h]
    have hlt' : C ^^^ (1 <<< a) < 2 ^ k := by
      refine Nat.xor_lt_two_pow hlt ?_
      rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) ha
    have e1 : ((mset (lab k) k C : Finset (Fin k)) : Set (Fin k)) \ {lab k a} =
        (mset (lab k) k (C ^^^ (1 <<< a)) : Finset (Fin k)) := by
      ext t
      obtain ⟨i, hi, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
      rw [Set.mem_sdiff, mem_coe, mem_coe, (labels_lab k).mem_mset_apply hi, (labels_lab k).mem_mset_apply hi, hbit,
        Set.mem_singleton_iff]
      exact and_congr_right fun _ => not_congr ⟨fun h => (labels_lab k).inj hi ha h, fun h => h ▸ rfl⟩
    rw [e1, listMatroid_indep h hlt']
    exact ⟨Y, hY, h6⟩

/-- The circuits in the list `Cs` show that the matroid is connected. -/
noncomputable def connectedOk (k : ℕ) (L Cs : List ℕ) : Bool :=
  sel (allB (circuitOk k L) Cs)
    (allB (fun a => allB (fun b => sel (a.beq b) true (anyB (fun C => sel (bit C a) (bit C b) false) Cs)) (List.range k))
      (List.range k)) false

theorem connected_of_ok (h : listOk k L = true) {Cs : List ℕ} (hC : connectedOk k L Cs = true) :
    Connected (listMatroid k L h) := by
  unfold connectedOk at hC
  rw [and_sel] at hC
  intro s _ t _ hst
  obtain ⟨a, ha, rfl⟩ := (labels_lab k).exists_lt (mem_univ s)
  obtain ⟨b, hb, rfl⟩ := (labels_lab k).exists_lt (mem_univ t)
  have h1 := allB_iff.1 (allB_iff.1 hC.2 a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  have hab : ¬ a.beq b = true := fun h => hst (by rw [Nat.eq_of_beq_eq_true h])
  rw [sel_eq, ite_eq_right hab] at h1
  obtain ⟨C, hC', h2⟩ := anyB_iff.1 h1
  rw [and_sel, bit_eq, bit_eq] at h2
  exact ⟨_, isCircuit_of_ok h (allB_iff.1 hC.1 C hC'), mem_coe.2 (((labels_lab k).mem_mset_apply ha).2 h2.1),
    mem_coe.2 (((labels_lab k).mem_mset_apply hb).2 h2.2)⟩

/-! ### Failure of the Kőnig property -/

/-- `A` and its complement are bases, and no basis whose complement is a basis separates all pairs. -/
noncomputable def unseparatedOk (k : ℕ) (L : List ℕ) (A : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  force (union L) fun T => sel (bit T A) (sel (bit T (full k ^^^ A))
    (sel (decide ((ps.map Prod.fst ++ ps.map Prod.snd).Nodup)) (sel (allB (fun p => sel (p.1.blt k) (p.2.blt k) false) ps)
      (allB (fun X => sel (bit T (full k ^^^ X)) (anyB (fun p => (bit X p.1).beq (bit X p.2)) ps) true) L) false) false)
    false) false

omit [NeZero k] in
theorem symmDiff_compl (A : Finset (Fin k)) : symmDiff A (univ \ A) = univ := by
  ext t; simp only [mem_symmDiff, mem_sdiff, mem_univ, true_and, iff_true, not_not]; tauto

/-- A single vertex with links on itself refutes the Kőnig property. -/
theorem not_konigN_of_ok (h : listOk k L = true) {Cs : List ℕ} (hC : connectedOk k L Cs = true) {A : ℕ}
    {ps : List (ℕ × ℕ)} (hu : unseparatedOk k L A ps = true) : ¬ KonigN (indepSys (listMatroid k L h)) 2 := by
  unfold unseparatedOk at hu
  rw [force_eq, and_sel, and_sel, and_sel, and_sel, bit_eq, bit_eq, testBit_union, testBit_union] at hu
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu
  have hA := (listOk_iff h).2.1 A h1
  have hB : (listMatroid k L h).IsBase (mset (lab k) k A : Set (Fin k)) := (listMatroid_isBase h hA).2 h1
  have hB' : (listMatroid k L h).IsBase ((univ \ mset (lab k) k A : Finset (Fin k)) : Set (Fin k)) := by
    rw [← mset_compl]; exact (listMatroid_isBase h (full_xor_lt hA)).2 h2
  have h3 := of_decide_eq_true h3
  have hlt : ∀ p ∈ ps, p.1 < k ∧ p.2 < k := fun p hp => by
    have := allB_iff.1 h4 p hp
    rw [and_sel] at this
    exact ⟨lt_of_blt this.1, lt_of_blt this.2⟩
  refine not_konigN_of_unseparated (connected_of_ok h hC) hB hB' (ι := Fin ps.length)
    (fun i => lab k ps[i].1) (fun i => lab k ps[i].2) ?_ (fun i => ?_) (fun i => ?_) ?_
  · have h6 := List.nodup_append.1 h3
    have g1 : ∀ i j : Fin ps.length, lab k ps[i].1 = lab k ps[j].1 → i = j := fun i j h => by
      have := (labels_lab k).inj (hlt _ (List.getElem_mem _)).1 (hlt _ (List.getElem_mem _)).1 h
      have h7 := (h6.1.getElem_inj_iff (i := i) (j := j) (hi := by simp) (hj := by simp)).1 (by simpa using this)
      exact Fin.ext h7
    have g2 : ∀ i j : Fin ps.length, lab k ps[i].2 = lab k ps[j].2 → i = j := fun i j h => by
      have := (labels_lab k).inj (hlt _ (List.getElem_mem _)).2 (hlt _ (List.getElem_mem _)).2 h
      have h7 := (h6.2.1.getElem_inj_iff (i := i) (j := j) (hi := by simp) (hj := by simp)).1 (by simpa using this)
      exact Fin.ext h7
    have g3 : ∀ i j : Fin ps.length, lab k ps[i].1 ≠ lab k ps[j].2 := fun i j h => by
      have := (labels_lab k).inj (hlt _ (List.getElem_mem _)).1 (hlt _ (List.getElem_mem _)).2 h
      exact h6.2.2 _ (List.mem_map_of_mem (List.getElem_mem _)) _ (List.mem_map_of_mem (List.getElem_mem _)) this
    rintro (i | i) (j | j) h
    · rw [g1 i j h]
    · exact absurd h (g3 i j)
    · exact absurd h.symm (g3 j i)
    · rw [g2 i j h]
  · rw [symmDiff_compl]; exact mem_univ _
  · rw [symmDiff_compl]; exact mem_univ _
  · rintro X ⟨_, hX1, hX2⟩
    have h0 : mset (lab k) k A ∩ (univ \ mset (lab k) k A) = ∅ := by ext t; simp
    rw [h0, empty_union] at hX1 hX2
    rw [symmDiff_compl] at hX2
    obtain ⟨Y, hY, rfl⟩ := exists_mask' X
    have hYL := (listMatroid_isBase h hY).1 hX1
    rw [← mset_compl] at hX2
    have hYL' := (listMatroid_isBase h (full_xor_lt hY)).1 hX2
    have h6 := allB_iff.1 h5 Y hYL
    rw [sel_eq, bit_eq, ite_eq_left ((testBit_union _ _).2 hYL')] at h6
    obtain ⟨p, hp, h7⟩ := anyB_iff.1 h6
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    rw [bit_eq, bit_eq] at h7
    refine ⟨⟨i, hi⟩, ?_⟩
    have h8 := hlt _ (List.getElem_mem hi)
    change lab k ps[i].1 ∈ _ ↔ lab k ps[i].2 ∈ _
    rw [(labels_lab k).mem_mset_apply h8.1, (labels_lab k).mem_mset_apply h8.2]
    have h9 : Y.testBit ps[i].1 = Y.testBit ps[i].2 := by
      revert h7; cases Y.testBit ps[i].1 <;> cases Y.testBit ps[i].2 <;> decide
    rw [h9]

/-- **Proposition 5.1.** `M(K₄)` does not have the Kőnig property, already for two colours. The pairs are
opposite edges of a cycle with four edges. -/
theorem MK4_not_konigN : ¬ KonigN (indepSys MK4) 2 :=
  not_konigN_of_ok (k := patK4.size) patK4_ok (Cs := [30, 45, 51]) (A := 19) (ps := [(1, 4), (2, 3)])
    (by decide +kernel) (by decide +kernel)

/-- **Computation 5.2.** The matroid `J` does not have the Kőnig property, already for two colours. -/
theorem MJ_not_konigN : ¬ KonigN (indepSys MJ) 2 :=
  not_konigN_of_ok (k := patJ.size) patJ_ok (Cs := [61, 211, 102, 170, 204]) (A := 23)
    (ps := [(1, 6), (2, 7), (3, 5)]) (by decide +kernel) (by decide +kernel)

end Trailcore
