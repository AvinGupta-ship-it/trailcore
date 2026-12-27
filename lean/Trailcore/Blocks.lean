import Trailcore.Masks
import Trailcore.Criteria
import Trailcore.Closure
import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Closure

/-!
# Block minors as families of bit masks

A block minor of a matroid is described by a labelling of the symmetric difference of two bases with the
numbers `0, …, m - 1`. This file translates between matroids and the families of `Trailcore.Masks`.
-/

namespace Trailcore

open Masks Finset
open scoped Matroid

/-- `M` has a minor isomorphic to `N`. -/
def HasMinorIso {T T' : Type} (M : Matroid T) (N : Matroid T') : Prop :=
  ∃ (f : T' → T) (hf : Set.InjOn f N.E), N.map f hf ≤m M

section
variable {T : Type}

/-- Bases of a minor, when one of them is known. -/
theorem isBase_minor_iff {M : Matroid T} {K E' X₀ : Set T} (hE : E' ⊆ M.E) (hd : Disjoint E' K) (hX₀ : X₀ ⊆ E')
    (h : M.IsBase (X₀ ∪ K)) (X : Set T) :
    (M ／ K ＼ (M.E \ E')).IsBase X ↔ X ⊆ E' ∧ M.IsBase (X ∪ K) := by
  have hK : M.Indep K := h.indep.subset Set.subset_union_right
  have h1 : ∀ Y, (M ／ K).IsBase Y ↔ M.IsBase (Y ∪ K) ∧ Disjoint Y K := fun Y => hK.contract_isBase_iff
  have h2 : (M ／ K).E \ (M.E \ E') = E' := by
    ext x
    simp only [Matroid.contract_ground, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h => h.2 h.1.1, fun h => ⟨⟨hE h, fun h' => Set.disjoint_left.1 hd h h'⟩, fun _ => h⟩⟩
  rw [Matroid.delete_eq_restrict, h2]
  have h3 : (M ／ K).IsBase X₀ := (h1 _).2 ⟨h, hd.mono_left hX₀⟩
  have h4 : (M ／ K).Spanning E' := h3.spanning.superset hX₀ (fun x hx => ⟨hE hx, Set.disjoint_left.1 hd hx⟩)
  rw [h4.isBase_restrict_iff, h1]
  exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hd.mono_left h.1⟩, h.1⟩⟩

/-- The Kőnig property does not depend on names of elements. -/
theorem Konig.of_map {T' : Type} {N : Matroid T'} {f : T' → T} {hf : Set.InjOn f N.E} (h : Konig (N.map f hf)) :
    Konig N := by
  intro n G hG
  have key : ∀ A : Finset G.E, cnt G.type A ∈ indepSys N → cnt (f ∘ G.type) A ∈ indepSys (N.map f hf) := by
    intro A hA
    rw [cnt_mem_indepSys] at hA ⊢
    refine ⟨fun e he e' he' h' => hA.1 he he' (hf ?_ ?_ h'), ?_⟩
    · exact hA.2.subset_ground ⟨e, he, rfl⟩
    · exact hA.2.subset_ground ⟨e', he', rfl⟩
    · rw [Matroid.map_indep_iff]; exact ⟨_, hA.2, by rw [Set.image_comp]⟩
  obtain ⟨c, h1, h2⟩ := h n ⟨G.E, G.L, G.R, G.left, G.right, f ∘ G.type⟩
    ⟨fun v => (hG.1 v).imp fun c hc i => key _ (hc i), fun v => (hG.2 v).imp fun c hc i => key _ (hc i)⟩
  -- every type occurs in an independent set
  have hE : ∀ e, G.type e ∈ N.E := fun e => by
    obtain ⟨c, hc⟩ := hG.1 (G.left e)
    have := (cnt_mem_indepSys.1 (hc (c e))).2.subset_ground
    exact this ⟨e, mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩), rfl⟩
  have back : ∀ A : Finset G.E, cnt (f ∘ G.type) A ∈ indepSys (N.map f hf) → cnt G.type A ∈ indepSys N := by
    intro A hA
    rw [cnt_mem_indepSys] at hA ⊢
    refine ⟨fun e he e' he' h' => hA.1 he he' (congrArg f h'), ?_⟩
    obtain ⟨I, hI, h'⟩ := (Matroid.map_indep_iff).1 hA.2
    have : G.type '' A = I := by
      refine (hf.image_eq_image_iff ?_ hI.subset_ground).1 ?_
      · rintro _ ⟨e, _, rfl⟩; exact hE e
      · rw [← Set.image_comp]; exact h'
    rw [this]; exact hI
  exact ⟨c, fun v i => back _ (h1 v i), fun v i => back _ (h2 v i)⟩

theorem Konig.not_hasMinorIso [Finite T] {T' : Type} {M : Matroid T} {N : Matroid T'} (h : Konig M)
    (hN : ¬ Konig N) : ¬ HasMinorIso M N := fun ⟨_, _, h'⟩ => hN (h.minor h').of_map

end

section labels
variable {T : Type} [DecidableEq T]

/-- The set of labels of `X`. -/
def mset (e : ℕ → T) (m X : ℕ) : Finset T := ((range m).filter fun i => X.testBit i = true).image e

theorem mem_mset {e : ℕ → T} {m X : ℕ} {t : T} : t ∈ mset e m X ↔ ∃ i < m, X.testBit i = true ∧ e i = t := by
  simp only [mset, mem_image, mem_filter, mem_range, and_assoc]

/-- `e` labels the elements of `S` with the numbers below `m`. -/
structure Labels (e : ℕ → T) (m : ℕ) (S : Finset T) : Prop where
  inj : Set.InjOn e {i | i < m}
  image : (range m).image e = S

variable {e : ℕ → T} {m : ℕ} {S : Finset T}

theorem Labels.mem (h : Labels e m S) {i : ℕ} (hi : i < m) : e i ∈ S := by
  rw [← h.image]; exact mem_image_of_mem _ (mem_range.2 hi)

theorem Labels.exists_lt (h : Labels e m S) {t : T} (ht : t ∈ S) : ∃ i < m, e i = t := by
  rw [← h.image] at ht
  obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
  exact ⟨i, mem_range.1 hi, rfl⟩

theorem Labels.mset_subset (h : Labels e m S) (X : ℕ) : mset e m X ⊆ S := by
  intro t ht; obtain ⟨i, hi, _, rfl⟩ := mem_mset.1 ht; exact h.mem hi

theorem Labels.mem_mset_apply (h : Labels e m S) {X i : ℕ} (hi : i < m) : e i ∈ mset e m X ↔ X.testBit i = true := by
  rw [mem_mset]
  constructor
  · rintro ⟨j, hj, h1, h2⟩; rw [← h.inj hj hi h2]; exact h1
  · intro h1; exact ⟨i, hi, h1, rfl⟩

/-- Every subset of `S` is the set of labels of a number. -/
theorem Labels.exists_mask (h : Labels e m S) (Y : Finset T) (hY : Y ⊆ S) :
    ∃ X, X < 2 ^ m ∧ mset e m X = Y := by
  classical
  let X : ℕ := union ((List.range m).filter fun i => decide (e i ∈ Y))
  have hX : ∀ i, X.testBit i = true ↔ i < m ∧ e i ∈ Y := fun i => by
    rw [testBit_union]; simp
  refine ⟨X, ?_, ?_⟩
  · refine Nat.lt_pow_two_of_testBit X fun i hi => ?_
    cases h1 : X.testBit i
    · rfl
    · have := ((hX i).1 h1).1; omega
  · ext t
    rw [mem_mset]
    constructor
    · rintro ⟨i, _, h1, rfl⟩; exact ((hX i).1 h1).2
    · intro ht
      obtain ⟨i, hi, rfl⟩ := h.exists_lt (hY ht)
      exact ⟨i, hi, (hX i).2 ⟨hi, ht⟩, rfl⟩

/-- The family of the sets `X` for which `Z ∪ X` is a basis. -/
def fam (M : Matroid T) (Z : Finset T) (e : ℕ → T) (m : ℕ) : ℕ → Prop := fun X =>
  M.IsBase ((Z ∪ mset e m X : Finset T) : Set T)

theorem fam_exchange {M : Matroid T} {Z : Finset T} (h : Labels e m S) (hZ : Disjoint Z S) :
    Exchange m (fam M Z e m) := by
  intro A B a ha hAa hBa hA hB
  have haZ : e a ∉ Z := fun h' => disjoint_left.1 hZ h' (h.mem ha)
  have h1 : e a ∈ ((Z ∪ mset e m A : Finset T) : Set T) \ ((Z ∪ mset e m B : Finset T) : Set T) := by
    refine ⟨mem_coe.2 (mem_union_right _ ((h.mem_mset_apply ha).2 hAa)), fun h' => ?_⟩
    rcases mem_union.1 (mem_coe.1 h') with h' | h'
    · exact haZ h'
    · rw [h.mem_mset_apply ha, hBa] at h'; cases h'
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hA.exchange hB h1
  have hyZ : y ∉ Z := fun h' => hy2 (mem_coe.2 (mem_union_left _ h'))
  have hyB : y ∈ mset e m B := (mem_union.1 (mem_coe.1 hy1)).resolve_left hyZ
  obtain ⟨b, hb, hBb, rfl⟩ := mem_mset.1 hyB
  have hAb : A.testBit b = false := by
    cases h2 : A.testBit b
    · rfl
    · exact absurd (mem_coe.2 (mem_union_right _ ((h.mem_mset_apply hb).2 h2))) hy2
  refine ⟨b, hb, hBb, hAb, ?_⟩
  unfold fam
  convert hy3 using 1
  ext t
  simp only [coe_union, Set.mem_union, mem_coe, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  rw [mem_mset, mem_mset]
  have hbit : ∀ i, ((A ^^^ (1 <<< a)) ||| (1 <<< b)).testBit i = true ↔ (A.testBit i = true ∧ i ≠ a) ∨ i = b := by
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, testBit_shiftLeft_one, testBit_shiftLeft_one, Bool.or_eq_true]
    rw [decide_eq_true_eq]
    by_cases h2 : a = i
    · subst h2
      rw [hAa, decide_eq_true rfl]
      exact ⟨fun h => h.elim (fun h => absurd h (by decide)) fun h => .inr h.symm,
        fun h => h.elim (fun h => absurd rfl h.2) fun h => .inr h.symm⟩
    · rw [decide_eq_false h2, Bool.xor_false]
      exact ⟨fun h => h.imp (fun h => ⟨h, Ne.symm h2⟩) Eq.symm, fun h => h.imp (fun h => h.1) Eq.symm⟩
  simp only [hbit]
  constructor
  · rintro (h2 | ⟨i, hi, h2 | rfl, rfl⟩)
    · exact .inr ⟨.inl h2, fun h' => haZ (h' ▸ h2)⟩
    · exact .inr ⟨.inr ⟨i, hi, h2.1, rfl⟩, fun h' => h2.2 (h.inj hi ha h')⟩
    · exact .inl rfl
  · rintro (rfl | ⟨h2 | ⟨i, hi, h2, rfl⟩, h3⟩)
    · exact .inr ⟨b, hb, .inr rfl, rfl⟩
    · exact .inl h2
    · exact .inr ⟨i, hi, .inl ⟨h2, fun h' => h3 (h' ▸ rfl)⟩, rfl⟩

/-- Relabelling. -/
theorem labels_comp (h : Labels e m S) {g : List ℕ} (hg : permOk m g = true) :
    Labels (fun i => e (g.getD i 0)) m S ∧ ∀ X, mset (fun i => e (g.getD i 0)) m X = mset e m (img g X) := by
  obtain ⟨hl, hnd, hmem⟩ := permOk_iff hg
  have hget : ∀ (i : ℕ) (hi : i < m), g.getD i 0 = g[i]'(by rw [hl]; exact hi) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact hi)]; rfl
  have hlt : ∀ i < m, g.getD i 0 < m := fun i hi => by
    rw [hget i hi]; exact (hmem _).1 (List.getElem_mem _)
  have hinj : ∀ i < m, ∀ j < m, g.getD i 0 = g.getD j 0 → i = j := fun i hi j hj h' => by
    rw [hget i hi, hget j hj] at h'; exact (hnd.getElem_inj_iff).1 h'
  have hL : Labels (fun i => e (g.getD i 0)) m S := by
    refine ⟨fun i hi j hj h' => hinj i hi j hj (h.inj (hlt i hi) (hlt j hj) h'), ?_⟩
    rw [← h.image]
    ext t
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, hlt i hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((hmem i).2 hi)
      exact ⟨j, by rw [← hl]; exact hj, by rw [hget j (by rw [← hl]; exact hj)]⟩
  refine ⟨hL, fun X => ?_⟩
  ext t
  rw [mem_mset, mem_mset]
  constructor
  · rintro ⟨i, hi, h1, rfl⟩
    refine ⟨_, hlt i hi, (testBit_img _ _ _).2 ⟨i, h1, ?_⟩, rfl⟩
    rw [hget i hi]; exact List.getElem?_eq_getElem _
  · rintro ⟨j, _, h1, rfl⟩
    obtain ⟨i, h2, h3⟩ := (testBit_img _ _ _).1 h1
    obtain ⟨hi, h4⟩ := List.getElem?_eq_some_iff.1 h3
    have hi : i < m := by rw [← hl]; exact hi
    exact ⟨i, hi, h2, by rw [hget i hi, h4]⟩

theorem mset_comp (h : Labels e m S) {g : List ℕ} (hg : permOk m g = true) (X : ℕ) :
    mset (fun i => e (g.getD i 0)) m X = mset e m (img g X) := (labels_comp h hg).2 X

theorem fam_comp {M : Matroid T} {Z : Finset T} (h : Labels e m S) {g : List ℕ} (hg : permOk m g = true) :
    Labels (fun i => e (g.getD i 0)) m S ∧
      fam M Z (fun i => e (g.getD i 0)) m = fun X => fam M Z e m (img g X) := by
  refine ⟨(labels_comp h hg).1, funext fun X => ?_⟩
  unfold fam; rw [mset_comp h hg]

theorem mset_xor_full (h : Labels e m S) (X : ℕ) : mset e m (((1 <<< m) - 1) ^^^ X) = S \ mset e m X := by
  have hb : ∀ i < m, (((1 <<< m) - 1) ^^^ X).testBit i = !X.testBit i := fun i hi => by
    rw [Nat.testBit_xor, testBit_full, decide_eq_true hi, Bool.true_xor]
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, h1, rfl⟩ := mem_mset.1 ht
    rw [hb i hi] at h1
    refine mem_sdiff.2 ⟨h.mem hi, fun h2 => ?_⟩
    rw [h.mem_mset_apply hi] at h2; rw [h2] at h1; cases h1
  · intro ht
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ht
    obtain ⟨i, hi, rfl⟩ := h.exists_lt h1
    rw [h.mem_mset_apply hi] at h2 ⊢
    rw [hb i hi]; simpa using h2

/-- The partner map of a list of pairs is an involution without fixed points. -/
theorem partner_involution (l : List ℕ) : l.Nodup → l.length % 2 = 0 →
    ∀ i ∈ l, partner l (partner l i) = i ∧ partner l i ≠ i := by
  induction l using List.twoStepInduction with
  | nil => intro _ _ i hi; exact absurd hi List.not_mem_nil
  | singleton a => intro _ h _ _; simp at h
  | cons_cons a b l ih _ =>
    intro hnd hlen i hi
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h2
    have hab : a ≠ b := fun h => h1 (h ▸ List.mem_cons_self)
    by_cases hia : i = a
    · subst hia; simp [partner, hab.symm]
    · by_cases hib : i = b
      · subst hib; simp [partner, hab, hab.symm]
      · have hil : i ∈ l := by simpa [hia, hib] using hi
        have h5 := partner_mem l i hil
        have h6 : partner l i ≠ a := fun h => h1 (h ▸ List.mem_cons_of_mem _ h5)
        have h7 : partner l i ≠ b := fun h => h3 (h ▸ h5)
        have := ih h4 (by simp only [List.length_cons] at hlen; omega) i hil
        simpa [partner, hia, hib, h6, h7] using this

/-- A list of pairs of labels whose transversals satisfy `P` gives a pairing whose transversals and their
complements satisfy `P`. -/
theorem exists_pairing {l : List ℕ} (hnd : l.Nodup) (hlen : l.length % 2 = 0) (hinj : Set.InjOn e {i | i ∈ l})
    (hS : ∀ t, t ∈ S ↔ ∃ i ∈ l, e i = t) {P : Finset T → Prop}
    (hP : ∀ X ∈ transversals l, P ((l.toFinset.filter fun i => X.testBit i = true).image e)) :
    ∃ σ : T → T, (∀ p ∈ S, σ p ∈ S) ∧ (∀ p ∈ S, σ (σ p) = p) ∧ (∀ p ∈ S, σ p ≠ p) ∧
      ∀ Y ⊆ S, (∀ p ∈ S, (p ∈ Y ↔ σ p ∉ Y)) → P Y ∧ P (S \ Y) := by
  choose! u hu hu' using fun t (ht : t ∈ S) => (hS t).1 ht
  have mem : ∀ i ∈ l, e i ∈ S := fun i hi => (hS _).2 ⟨i, hi, rfl⟩
  have huk : ∀ i ∈ l, u (e i) = i := fun i hi => hinj (hu _ (mem i hi)) hi (hu' _ (mem i hi))
  have hpl := partner_mem l
  have hp2 := partner_involution l hnd hlen
  have trans : ∀ Y ⊆ S, (∀ p ∈ S, (p ∈ Y ↔ e (partner l (u p)) ∉ Y)) → P Y := by
    intro Y hY hYσ
    let X : ℕ := union (l.filter fun i => decide (e i ∈ Y))
    have hX : ∀ i, X.testBit i = true ↔ i ∈ l ∧ e i ∈ Y := fun i => by rw [testBit_union]; simp
    have hXY : (l.toFinset.filter fun i => X.testBit i = true).image e = Y := by
      ext t
      simp only [mem_image, mem_filter, List.mem_toFinset, hX]
      constructor
      · rintro ⟨i, ⟨_, _, h1⟩, rfl⟩; exact h1
      · intro ht; exact ⟨u t, ⟨hu t (hY ht), hu t (hY ht), by rw [hu' t (hY ht)]; exact ht⟩, hu' t (hY ht)⟩
    rw [← hXY]
    refine hP X (mem_transversals l X hnd hlen (fun i hi => ((hX i).1 hi).1) fun i hi => ?_)
    have h1 := hYσ (e i) (mem i hi)
    rw [huk i hi] at h1
    have h2 := hX i
    have h3 := hX (partner l i)
    have h4 := hpl i hi
    rw [h2, ← Bool.not_eq_true, h3]; tauto
  refine ⟨fun t => e (partner l (u t)), fun t ht => mem _ (hpl _ (hu t ht)), fun t ht => ?_, fun t ht => ?_,
    fun Y hY hYσ => ⟨trans Y hY hYσ, trans _ sdiff_subset fun p hp => ?_⟩⟩
  · simp only
    rw [huk _ (hpl _ (hu t ht)), (hp2 _ (hu t ht)).1, hu' t ht]
  · intro h'
    exact (hp2 _ (hu t ht)).2 (hinj (hpl _ (hu t ht)) (hu t ht) (h'.trans (hu' t ht).symm))
  · have h1 := hYσ p hp
    have h2 : e (partner l (u p)) ∈ S := mem _ (hpl _ (hu p hp))
    simp only [mem_sdiff, hp, h2, true_and, not_not]
    rw [h1, not_not]

/-- If the block minor has no universally valid pairing, the family is irreducible. -/
theorem fam_irreducible {M : Matroid T} {B B' : Finset T} (h : Labels e m (symmDiff B B'))
    (hR : ¬ ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ) :
    Irreducible m (fam M (B ∩ B') e m) := by
  intro l hl hm
  by_contra hc
  push Not at hc
  obtain ⟨hlen, hnd, hmem⟩ := permOk_iff hl
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_pairing (S := symmDiff B B') (e := e) hnd (by rw [hlen]; exact hm)
    (fun i hi j hj h' => h.inj ((hmem i).1 hi) ((hmem j).1 hj) h')
    (fun t => ⟨fun ht => by obtain ⟨i, hi, h'⟩ := h.exists_lt ht; exact ⟨i, (hmem i).2 hi, h'⟩,
      by rintro ⟨i, hi, rfl⟩; exact h.mem ((hmem i).1 hi)⟩)
    (P := fun Y => M.IsBase ((B ∩ B' ∪ Y : Finset T) : Set T)) (fun X hX => by
      have := hc X hX
      unfold fam mset at this
      have e1 : l.toFinset = range m := by ext i; rw [List.mem_toFinset, hmem, mem_range]
      rw [e1]; exact this)
  exact hR ⟨σ, h1, h2, h3, fun Y hY hYσ => ⟨hY, h4 Y hY hYσ⟩⟩

/-- The pattern lists the bases of `N` in terms of the labelling `e'`, and all other sets with the same
number `r` of elements. -/
structure Describes {T' : Type} [DecidableEq T'] (P : Pattern) (N : Matroid T') (e' : ℕ → T') (E : Finset T')
    (r : ℕ) : Prop where
  ground : N.E = (E : Set T')
  labels : Labels e' P.size E
  nonempty : ∃ X, X ∈ P.ins
  base_iff : ∀ X < 2 ^ P.size, N.IsBase (mset e' P.size X : Set T') ↔ X ∈ P.ins
  ins_card : ∀ X ∈ P.ins, #(mset e' P.size X) = r
  total : ∀ X < 2 ^ P.size, #(mset e' P.size X) = r → X ∈ P.ins ∨ X ∈ P.outs

/-- An occurrence of the pattern gives a minor. -/
theorem fam_avoids {T' : Type} [DecidableEq T'] {P : Pattern} {N : Matroid T'} {e' : ℕ → T'} {E : Finset T'}
    {r : ℕ} (hP : Describes P N e' E r) {M : Matroid T} {Z : Finset T} (h : Labels e m S) (hZ : Disjoint Z S)
    (hSE : (S : Set T) ⊆ M.E) (hM : ¬ HasMinorIso M N) : Avoids m (fam M Z e m) P := by
  classical
  rintro C l hl _ ⟨hins, houts⟩
  apply hM
  -- the side conditions
  unfold placeOk at hl
  simp only [sel_eq] at hl
  split_ifs at hl with h1 h2 h3
  have hlen : l.length = P.size := Nat.eq_of_beq_eq_true h1
  have hlt : ∀ a ∈ l, a < m := fun a ha => lt_of_blt (List.all_eq_true.1 h2 a ha)
  have hnd : l.Nodup := of_decide_eq_true h3
  have hCl : ∀ a ∈ l, C.testBit a = false := by
    intro a ha
    have h4 := Nat.eq_of_beq_eq_true hl
    have h5 : (union l &&& C).testBit a = false := by rw [h4]; exact Nat.zero_testBit a
    rw [Nat.testBit_and, (testBit_union l a).2 ha, Bool.true_and] at h5
    exact h5
  have hget : ∀ i (hi : i < P.size), l.getD i 0 = l[i]'(by rw [hlen]; exact hi) := fun i hi => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hi)]; rfl
  have hgmem : ∀ i < P.size, l.getD i 0 ∈ l := fun i hi => by rw [hget i hi]; exact List.getElem_mem _
  choose! u hu hu' using fun t (ht : t ∈ E) => hP.labels.exists_lt ht
  let f : T' → T := fun t => e (l.getD (u t) 0)
  have hf : Set.InjOn f E := by
    intro t ht t' ht' h'
    have h4 := h.inj (hlt _ (hgmem _ (hu t ht))) (hlt _ (hgmem _ (hu t' ht'))) h'
    rw [hget _ (hu t ht), hget _ (hu t' ht')] at h4
    have h5 := (hnd.getElem_inj_iff).1 h4
    rw [← hu' t ht, h5, hu' t' ht']
  have hue : ∀ i < P.size, u (e' i) = i := fun i hi =>
    hP.labels.inj (hu _ (hP.labels.mem hi)) hi (hu' _ (hP.labels.mem hi))
  -- the image of the labels of a mask
  have himg : ∀ X, (mset e' P.size X).image f = mset e m (img l X) := by
    intro X
    ext t
    rw [mem_image, mem_mset]
    constructor
    · rintro ⟨t', ht', rfl⟩
      obtain ⟨i, hi, h4, rfl⟩ := mem_mset.1 ht'
      refine ⟨_, hlt _ (hgmem _ hi), (testBit_img _ _ _).2 ⟨i, h4, ?_⟩, ?_⟩
      · rw [hget i hi]; exact List.getElem?_eq_getElem _
      · simp only [f]; rw [hue i hi]
    · rintro ⟨j, _, h4, rfl⟩
      obtain ⟨i, h5, h6⟩ := (testBit_img _ _ _).1 h4
      obtain ⟨hi, h7⟩ := List.getElem?_eq_some_iff.1 h6
      have hi' : i < P.size := by rw [← hlen]; exact hi
      refine ⟨e' i, mem_mset.2 ⟨i, hi', h5, rfl⟩, ?_⟩
      simp only [f]; rw [hue i hi', hget i hi', h7]
  have himgl : ∀ X j, (img l X).testBit j = true → j ∈ l := fun X j hj => by
    obtain ⟨i, _, h6⟩ := (testBit_img _ _ _).1 hj
    exact List.mem_of_getElem? h6
  let K : Finset T := Z ∪ mset e m C
  have hbase : ∀ X, (M.IsBase (((mset e' P.size X).image f : Finset T) ∪ K : Set T) ↔ fam M Z e m (img l X ||| C)) := by
    intro X
    rw [himg]
    unfold fam
    refine iff_of_eq (congrArg _ ?_)
    ext t
    simp only [K, coe_union, Set.mem_union, mem_coe, mem_mset, Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro (⟨i, hi, h4, h5⟩ | h4 | ⟨i, hi, h4, h5⟩)
      · exact .inr ⟨i, hi, .inl h4, h5⟩
      · exact .inl h4
      · exact .inr ⟨i, hi, .inr h4, h5⟩
    · rintro (h4 | ⟨i, hi, h4 | h4, h5⟩)
      · exact .inr (.inl h4)
      · exact .inl ⟨i, hi, h4, h5⟩
      · exact .inr (.inr ⟨i, hi, h4, h5⟩)
  let E' : Finset T := E.image f
  have hE'S : E' ⊆ S := by
    intro t ht; obtain ⟨t', ht', rfl⟩ := mem_image.1 ht; exact h.mem (hlt _ (hgmem _ (hu t' ht')))
  have hd : Disjoint (E' : Set T) K := by
    rw [Set.disjoint_left]
    intro t ht htK
    obtain ⟨t', ht', rfl⟩ := mem_image.1 (mem_coe.1 ht)
    rcases mem_union.1 (mem_coe.1 htK) with h4 | h4
    · exact disjoint_left.1 hZ h4 (hE'S (mem_coe.1 ht))
    · rw [h.mem_mset_apply (hlt _ (hgmem _ (hu t' ht'))), hCl _ (hgmem _ (hu t' ht'))] at h4; cases h4
  obtain ⟨X₀, hX₀⟩ := hP.nonempty
  have hsub : ∀ X, (mset e' P.size X).image f ⊆ E' := fun X => image_subset_image (hP.labels.mset_subset X)
  have hB₀ := (hbase X₀).2 (hins X₀ hX₀)
  have hcardf : ∀ X, #((mset e' P.size X).image f) = #(mset e' P.size X) := fun X =>
    card_image_of_injOn (hf.mono (coe_subset.2 (hP.labels.mset_subset X)))
  -- the bases of the minor
  have key : ∀ X < 2 ^ P.size, (M.IsBase (((mset e' P.size X).image f : Finset T) ∪ K : Set T) ↔
      N.IsBase (mset e' P.size X : Set T')) := by
    intro X hX
    rw [hP.base_iff X hX]
    constructor
    · intro h4
      -- all bases have the same number of elements
      have h5 := h4.ncard_eq_ncard_of_isBase hB₀
      rw [Set.ncard_union_eq (hd.mono_left (coe_subset.2 (hsub X))) (finite_toSet _) (finite_toSet _),
        Set.ncard_union_eq (hd.mono_left (coe_subset.2 (hsub X₀))) (finite_toSet _) (finite_toSet _),
        Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset, hcardf, hcardf, hP.ins_card X₀ hX₀] at h5
      rcases hP.total X hX (Nat.add_right_cancel h5) with h6 | h6
      · exact h6
      · exact absurd ((hbase X).1 h4) (houts X h6)
    · intro h4; exact (hbase X).2 (hins X h4)
  have hE'M : (E' : Set T) ⊆ M.E := (coe_subset.2 hE'S).trans hSE
  have hminor := isBase_minor_iff hE'M hd (coe_subset.2 (hsub X₀)) hB₀
  refine ⟨f, by rw [hP.ground]; exact hf, ?_⟩
  have : N.map f (by rw [hP.ground]; exact hf) = M ／ (K : Set T) ＼ (M.E \ (E' : Set T)) := by
    refine Matroid.ext_isBase ?_ fun Y hY => ?_
    · rw [Matroid.map_ground, hP.ground, Matroid.delete_ground, Matroid.contract_ground]
      ext t
      simp only [E', coe_image, Set.mem_sdiff, not_and, not_not]
      constructor
      · intro ht
        have ht' : t ∈ (E' : Set T) := by simpa [E'] using ht
        exact ⟨⟨hE'M ht', Set.disjoint_left.1 hd ht'⟩, fun _ => ht⟩
      · intro ht; exact ht.2 ht.1.1
    · rw [Matroid.map_ground, hP.ground] at hY
      rw [hminor, Matroid.map_isBase_iff]
      constructor
      · rintro ⟨B₀, hB, rfl⟩
        have hBE : B₀ ⊆ (E : Set T') := by rw [← hP.ground]; exact hB.subset_ground
        lift B₀ to Finset T' using E.finite_toSet.subset hBE
        obtain ⟨X, hX, rfl⟩ := hP.labels.exists_mask B₀ (coe_subset.1 hBE)
        rw [← coe_image]
        exact ⟨coe_subset.2 (hsub X), (key X hX).2 hB⟩
      · rintro ⟨h4, h5⟩
        obtain ⟨Y₀, h6, rfl⟩ := Set.subset_image_iff.1 hY
        lift Y₀ to Finset T' using E.finite_toSet.subset h6
        obtain ⟨X, hX, rfl⟩ := hP.labels.exists_mask Y₀ (coe_subset.1 h6)
        rw [← coe_image] at h5
        exact ⟨_, (key X hX).1 h5, rfl⟩
  rw [this]
  exact ⟨_, _, rfl⟩

end labels

end Trailcore
