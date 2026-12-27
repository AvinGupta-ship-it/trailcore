import Trailcore.FailureOne
import Trailcore.FailureTwo
import Trailcore.Dichotomy

/-!
# Universally invalid pairings in rank five

Computation 12.2: a block minor with ten elements that has a universally invalid pairing has a minor isomorphic to
`M(K₄)`, `J`, `F₁`, `F₂`, `F₃` or `F₄`.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-! ### Labels for a pairing -/

/-- The elements of a set with a pairing can be listed such that the pairs are consecutive. -/
theorem exists_pair_list {T : Type} [DecidableEq T] (t₀ : T) (σ : T → T) : ∀ (n : ℕ) (S : Finset T), #S = 2 * n → (∀ p ∈ S, σ p ∈ S) →
    (∀ p ∈ S, σ (σ p) = p) → (∀ p ∈ S, σ p ≠ p) → ∃ e : ℕ → T, Labels e (2 * n) S ∧ ∀ i < n, σ (e (2 * i)) = e (2 * i + 1) := by
  intro n
  induction n with
  | zero =>
    intro S hS _ _ _
    obtain rfl := card_eq_zero.1 hS
    exact ⟨fun _ => t₀, ⟨fun i hi => absurd hi (by simp), by simp⟩, by simp⟩
  | succ n ih =>
    intro S hS h1 h2 h3
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #S)
    have hb := h1 a ha
    have hab := h3 a ha
    let S' := (S.erase a).erase (σ a)
    have hS'm : ∀ t, t ∈ S' ↔ t ≠ σ a ∧ t ≠ a ∧ t ∈ S := fun t => by simp only [S', mem_erase]
    have hS' : #S' = 2 * n := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hab, hb⟩), card_erase_of_mem ha]; omega
    obtain ⟨e, he, hpair⟩ := ih S' hS' (fun p hp => by
        obtain ⟨h4, h5, h6⟩ := (hS'm p).1 hp
        refine (hS'm _).2 ⟨fun h => h5 ?_, fun h => h4 ?_, h1 p h6⟩
        · rw [← h2 p h6, h, h2 a ha]
        · rw [← h, h2 p h6]) (fun p hp => h2 p ((hS'm p).1 hp).2.2) (fun p hp => h3 p ((hS'm p).1 hp).2.2)
    let e' : ℕ → T := fun i => if i < 2 * n then e i else if i = 2 * n then a else σ a
    have e1 : ∀ i < 2 * n, e' i = e i := fun i hi => by simp only [e', hi, ite_true]
    have e2 : e' (2 * n) = a := by simp [e']
    have e3 : e' (2 * n + 1) = σ a := by simp [e']
    refine ⟨e', ⟨fun i hi j hj h => ?_, ?_⟩, fun i hi => ?_⟩
    · have hi : i < 2 * (n + 1) := hi
      have hj : j < 2 * (n + 1) := hj
      have mem : ∀ i < 2 * n, e i ≠ a ∧ e i ≠ σ a := fun i hi =>
        have := (hS'm _).1 (he.mem hi); ⟨this.2.1, this.1⟩
      have cases3 : ∀ i < 2 * (n + 1), i < 2 * n ∨ i = 2 * n ∨ i = 2 * n + 1 := fun i hi => by omega
      rcases cases3 i hi with h4 | rfl | rfl <;> rcases cases3 j hj with h5 | rfl | rfl
      · rw [e1 i h4, e1 j h5] at h; exact he.inj h4 h5 h
      · rw [e1 i h4, e2] at h; exact absurd h (mem i h4).1
      · rw [e1 i h4, e3] at h; exact absurd h (mem i h4).2
      · rw [e1 j h5, e2] at h; exact absurd h.symm (mem j h5).1
      · rfl
      · rw [e2, e3] at h; exact absurd h.symm hab
      · rw [e1 j h5, e3] at h; exact absurd h.symm (mem j h5).2
      · rw [e2, e3] at h; exact absurd h hab
      · rfl
    · ext t
      simp only [mem_image, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        by_cases h4 : i < 2 * n
        · rw [e1 i h4]; exact ((hS'm _).1 (he.mem h4)).2.2
        · by_cases h5 : i = 2 * n
          · rw [h5, e2]; exact ha
          · rw [show i = 2 * n + 1 by omega, e3]; exact hb
      · intro ht
        by_cases h4 : t = a
        · exact ⟨2 * n, by omega, by rw [e2, h4]⟩
        by_cases h5 : t = σ a
        · exact ⟨2 * n + 1, by omega, by rw [e3, h5]⟩
        obtain ⟨i, hi, rfl⟩ := he.exists_lt ((hS'm t).2 ⟨h5, h4, ht⟩)
        exact ⟨i, by omega, e1 i hi⟩
    · by_cases h4 : i < n
      · rw [e1 _ (by omega), e1 _ (by omega)]; exact hpair i h4
      · obtain rfl : i = n := by omega
        rw [e2, e3]

/-- An arrangement of the pairs: first those contained in the set `X`, then those that avoid it, then the others, with the
element of `X` first. -/
def arrange (X : ℕ) : List ℕ :=
  ((List.range 5).filter fun i => X.testBit (2 * i) ∧ X.testBit (2 * i + 1)).flatMap (fun i => [2 * i, 2 * i + 1]) ++
    ((List.range 5).filter fun i => ¬ X.testBit (2 * i) ∧ ¬ X.testBit (2 * i + 1)).flatMap (fun i => [2 * i, 2 * i + 1]) ++
    ((List.range 5).filter fun i => X.testBit (2 * i) ≠ X.testBit (2 * i + 1)).flatMap fun i =>
      if X.testBit (2 * i) then [2 * i, 2 * i + 1] else [2 * i + 1, 2 * i]

/-- Every set with five elements that is not a transversal can be moved to one of two sets. -/
theorem arrange_spec : ∀ X < 1024, pop 10 X = 5 → (∀ i < 5, X.testBit (2 * i) = !X.testBit (2 * i + 1)) ∨
    (permOk 10 (arrange X) = true ∧ (img (arrange X) 339 = X ∨ img (arrange X) 271 = X) ∧
      ∀ i < 5, (arrange X).getD (2 * i) 0 / 2 = (arrange X).getD (2 * i + 1) 0 / 2) := by decide +kernel

theorem crossing_spec : ∀ X ∈ crossing, ∀ i < 5, X.testBit (2 * i) = !X.testBit (2 * i + 1) := by decide +kernel

/-- **Computation 12.2.** A block minor with ten elements of a matroid without minors isomorphic to `M(K₄)`, `J`, `F₁`,
`F₂`, `F₃` and `F₄` has no universally invalid pairing. -/
theorem exists_split_transversal {T : Type} [DecidableEq T] {M : Matroid T} (hK : ¬ HasMinorIso M MK4)
    (hJ : ¬ HasMinorIso M MJ) (h1 : ¬ HasMinorIso M F1) (h2 : ¬ HasMinorIso M F2) (h3 : ¬ HasMinorIso M F3)
    (h4 : ¬ HasMinorIso M F4) {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T))
    (hc : #(symmDiff B B') = 10) (σ : T → T) (hσ1 : ∀ p ∈ symmDiff B B', σ p ∈ symmDiff B B')
    (hσ2 : ∀ p ∈ symmDiff B B', σ (σ p) = p) (hσ3 : ∀ p ∈ symmDiff B B', σ p ≠ p) :
    ∃ X ∈ splits M B B', ∀ p ∈ symmDiff B B', (p ∈ X ↔ σ p ∉ X) := by
  by_contra hno
  push Not at hno
  have hZ : Disjoint (B ∩ B') (symmDiff B B') := by
    rw [disjoint_left]; intro t h1 h2
    rw [mem_inter] at h1; rw [mem_symmDiff] at h2; tauto
  have hSE : ((symmDiff B B' : Finset T) : Set T) ⊆ M.E := by
    intro t ht
    rcases mem_symmDiff.1 (mem_coe.1 ht) with h | h
    · exact hB.subset_ground h.1
    · exact hB'.subset_ground h.1
  obtain ⟨t₀, -⟩ := card_pos.1 (by omega : 0 < #(symmDiff B B'))
  obtain ⟨e, he, hpair⟩ := exists_pair_list t₀ σ 5 _ hc hσ1 hσ2 hσ3
  have he : Labels e 10 (symmDiff B B') := he
  -- a transversal is not a valid split
  have trans : ∀ (e : ℕ → T), Labels e 10 (symmDiff B B') → (∀ i < 5, σ (e (2 * i)) = e (2 * i + 1)) → ∀ X : ℕ,
      (∀ i < 5, X.testBit (2 * i) = !X.testBit (2 * i + 1)) → mset e 10 X ∉ splits M B B' := by
    intro e he hpair X hX hXs
    obtain ⟨p, hp, h5⟩ := hno _ hXs
    obtain ⟨i, hi, rfl⟩ := he.exists_lt hp
    have h6 : σ (e i) = e (if i % 2 = 0 then i + 1 else i - 1) := by
      split_ifs with h
      · have := hpair (i / 2) (by omega)
        rwa [show 2 * (i / 2) = i by omega] at this
      · have := hpair (i / 2) (by omega)
        rw [show 2 * (i / 2) + 1 = i by omega] at this
        rw [← this, hσ2 _ (he.mem (by omega)), show 2 * (i / 2) = i - 1 by omega]
    rw [h6, he.mem_mset_apply hi, he.mem_mset_apply (by split_ifs <;> omega)] at h5
    split_ifs at h5 with h
    · have := hX (i / 2) (by omega)
      rw [show 2 * (i / 2) = i by omega] at this
      rw [this] at h5; revert h5; cases X.testBit (i + 1) <;> simp
    · have := hX (i / 2) (by omega)
      rw [show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) = i - 1 by omega] at this
      rw [this] at h5; revert h5; cases X.testBit i <;> simp
  -- move a valid split to one of the two standard positions
  have hA := sdiff_mem_splits hB hB'
  obtain ⟨X, hX, hXA⟩ := he.exists_mask _ hA.1
  have hpop : pop 10 X = 5 := by
    have h5 := card_mset he X
    rw [hXA] at h5
    have h6 := (isSplitFamily_splits hB hB').card _ hA
    have h7 := (isSplitFamily_splits hB hB').card _ ((isSplitFamily_splits hB hB').compl _ hA)
    have h8 := card_sdiff_add_card_eq_card hA.1
    omega
  rcases arrange_spec X hX hpop with h5 | ⟨hg, hF, hg2⟩
  · exact trans e he hpair X h5 (hXA ▸ hA)
  have hL := (labels_comp he hg).1
  have hms := mset_comp he hg
  set e' : ℕ → T := fun i => e ((arrange X).getD i 0) with he'
  have hpair' : ∀ i < 5, σ (e' (2 * i)) = e' (2 * i + 1) := by
    intro i hi
    have hlt : ∀ j < 10, (arrange X).getD j 0 < 10 := fun j hj => by
      obtain ⟨hl, _, hmem⟩ := permOk_iff hg
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hj)]
      exact (hmem _).1 (List.getElem_mem _)
    have hne : (arrange X).getD (2 * i) 0 ≠ (arrange X).getD (2 * i + 1) 0 := fun h => by
      have := hL.inj (show 2 * i < 10 by omega) (show 2 * i + 1 < 10 by omega) (congrArg e h); omega
    have h5 := hg2 i hi
    have h6 := hlt (2 * i) (by omega)
    have h7 := hlt (2 * i + 1) (by omega)
    change σ (e _) = e _
    generalize (arrange X).getD (2 * i) 0 = a at *
    generalize (arrange X).getD (2 * i + 1) 0 = b at *
    have h8 := hpair (a / 2) (by omega)
    rcases Nat.lt_or_ge a b with h9 | h9
    · rwa [show 2 * (a / 2) = a by omega, show a + 1 = b by omega] at h8
    · rw [show 2 * (a / 2) = b by omega, show b + 1 = a by omega] at h8
      rw [← h8, hσ2 _ (he.mem h7)]
  have model : ∀ F, img (arrange X) F = X → ∃ φ, Model (failRules F) φ := by
    intro F hF
    refine exists_model_of_labels (M := M) (B := B) (B' := B') (R := failRules F) hL (fun Y hY => ?_) (fun Y hY => ?_)
      (fun h => absurd h (by simp [failRules]))
      (fun h => absurd h (by simp [failRules])) fun P hP e he => ?_
    · have h5 : mset e' 10 F ∈ splits M B B' := by rw [hms, hF, hXA]; exact hA
      rcases (by simpa [failRules] using hY : Y = F ∨ Y = 1023 ^^^ F) with rfl | rfl
      · exact h5.2.1
      · change M.IsBase _
        have h6 : mset e' 10 (1023 ^^^ F) = symmDiff B B' \ mset e' 10 F := mset_xor_full hL F
        rw [show (failRules F).size = 10 from rfl, h6]; exact h5.2.2
    · exact trans e' hL hpair' Y (crossing_spec Y hY)
    · rcases (by simpa [failRules] using hP : P = patK4 ∨ P = patJ ∨ P = patF1 ∨ P = patF2 ∨ P = patF3 ∨ P = patF4) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact fam_avoids MK4_describes he hZ hSE hK
      · exact fam_avoids MJ_describes he hZ hSE hJ
      · exact fam_avoids F1_describes he hZ hSE h1
      · exact fam_avoids F2_describes he hZ hSE h2
      · exact fam_avoids F3_describes he hZ hSE h3
      · exact fam_avoids F4_describes he hZ hSE h4
  rcases hF with h5 | h5
  · obtain ⟨φ, h⟩ := model 339 h5; exact fail1 φ h
  · obtain ⟨φ, h⟩ := model 271 h5; exact fail2 φ h

end Trailcore
