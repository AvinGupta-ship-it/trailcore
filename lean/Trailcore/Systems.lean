import Trailcore.Obstruction

/-!
# Systems of stars

A system consists of finitely many nodes, each of which is a pair of bases, and of links between their slots. The
slots of a pair `(B, B')` are the elements of `B ∆ B'` and two copies of every element of `B ∩ B'`. A solution
colours the slots with two colours such that each colour class at each node is independent (and then a basis) and
linked slots have different colours. For a connected matroid systems are equivalent to typed graphs whose stars
are covered by two independent sets (Lemmas 3.2 and 3.3).
-/

namespace Trailcore

open Finset

variable {T : Type} [DecidableEq T] {M : Matroid T}

/-- The slots of a pair of sets: a star with these types is covered by the two sets. -/
abbrev Slot (B B' : Finset T) : Type := {t // t ∈ symmDiff B B'} ⊕ ({t // t ∈ B ∩ B'} × Bool)

/-- The type of a slot. -/
def slotType {B B' : Finset T} : Slot B B' → T := Sum.elim (fun t => t) (fun z => z.1)

/-- The colouring of the slots of a node given by a subset of `B ∆ B'`. -/
def slotColour {B B' : Finset T} (X : Finset T) : Slot B B' → Fin 2 :=
  Sum.elim (fun t => if (t : T) ∈ X then 0 else 1) (fun z => if z.2 then 1 else 0)

/-- A valid split gives a proper colouring of the star. -/
theorem allowed_of_split {B B' X : Finset T} (hX : X ∈ splits M B B') :
    Allowed (indepSys M) (fun _ : Slot B B' => ()) slotType (slotColour X) := by
  obtain ⟨hXS, h1, h2⟩ := hX
  rintro ⟨⟩ i
  rw [cnt_mem_indepSys]
  constructor
  · rintro (⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩) hs (⟨y, hy⟩ | ⟨⟨y, hy⟩, k'⟩) hs' he
    · have : x = y := he
      subst this; rfl
    · have : x = y := he
      subst this
      simp only [mem_symmDiff, mem_inter] at hx hy; tauto
    · have : x = y := he
      subst this
      simp only [mem_symmDiff, mem_inter] at hx hy; tauto
    · have : x = y := he
      subst this
      have h1 := (mem_cls.1 (mem_coe.1 hs)).2
      have h2 := (mem_cls.1 (mem_coe.1 hs')).2
      have h3 : (if k then (1 : Fin 2) else 0) = if k' then 1 else 0 := h1.trans h2.symm
      have : k = k' := by revert h3; cases k <;> cases k' <;> decide
      rw [this]
  · refine (show M.Indep ((if i = 0 then B ∩ B' ∪ X else B ∩ B' ∪ (symmDiff B B' \ X) : Finset T) : Set T) by
      split_ifs; exacts [h1.indep, h2.indep]).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    have h3 := (mem_cls.1 (mem_coe.1 hs)).2
    subst h3
    rcases s with ⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩
    · by_cases hxB : x ∈ X
      · simp [slotType, slotColour, hxB]
      · simp only [slotType, slotColour, hxB, Sum.elim_inl, ite_false, mem_coe]
        simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, mem_union, mem_sdiff]
        exact .inr ⟨hx, hxB⟩
    · cases k <;> simp only [slotType, slotColour, Sum.elim_inr, mem_coe] <;> split_ifs <;>
        exact mem_union_left _ hx

/-- A proper colouring of the star gives a valid split. -/
theorem split_of_allowed [Finite T] {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T))
    {c : Slot B B' → Fin 2} (hc : Allowed (indepSys M) (fun _ : Slot B B' => ()) slotType c) :
    ((symmDiff B B').filter fun t => ∃ h : t ∈ symmDiff B B', c (.inl ⟨t, h⟩) = 0) ∈ splits M B B' := by
  classical
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  let F : Fin 2 → Finset T := fun j => (cls (fun _ : Slot B B' => ()) c () j).image slotType
  have hF : ∀ j t, t ∈ F j ↔ ∃ s, slotType s = t ∧ c s = j := by
    intro j t; simp only [F, mem_image, mem_cls, true_and]
    constructor <;> rintro ⟨s, h1, h2⟩ <;> exact ⟨s, h2, h1⟩
  have hFi : ∀ j, M.Indep (F j : Set T) := by
    intro j
    have := (cnt_mem_indepSys.1 (hc () j)).2
    rwa [← coe_image] at this
  have hZ : ∀ t (ht : t ∈ B ∩ B'), c (.inr (⟨t, ht⟩, false)) ≠ c (.inr (⟨t, ht⟩, true)) := by
    intro t ht e
    have := (cnt_mem_indepSys.1 (hc () (c (.inr (⟨t, ht⟩, true))))).1
      (mem_coe.2 (mem_cls.2 ⟨rfl, e⟩)) (mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) rfl
    exact Bool.false_ne_true (congrArg Prod.snd (Sum.inr_injective this))
  have hZF : ∀ j, B ∩ B' ⊆ F j := by
    intro j t ht
    rw [hF]
    have := hZ t ht
    by_cases h1 : c (.inr (⟨t, ht⟩, false)) = j
    · exact ⟨_, rfl, h1⟩
    · exact ⟨.inr (⟨t, ht⟩, true), rfl, by omega⟩
  have hSF : ∀ j t (ht : t ∈ symmDiff B B'), t ∈ F j ↔ c (.inl ⟨t, ht⟩) = j := by
    intro j t ht
    rw [hF]
    constructor
    · rintro ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩, h1, h2⟩
      · have : x = t := h1
        subst this; exact h2
      · have : x = t := h1
        subst this
        simp only [mem_symmDiff, mem_inter] at ht hx; tauto
    · intro h1; exact ⟨_, rfl, h1⟩
  have hFB : ∀ j, M.IsBase (F j : Set T) := by
    refine isBase_of_cover hB hB' hFi ?_ (subset_inter (hZF 0) (hZF 1))
    intro t ht
    by_cases h1 : t ∈ B ∩ B'
    · exact mem_union_left _ (hZF 0 h1)
    · have h2 : t ∈ symmDiff B B' := by
        simp only [mem_symmDiff, mem_inter, mem_union] at *; tauto
      rw [mem_union, hSF 0 t h2, hSF 1 t h2]; exact hfin2 _
  have hFsub : ∀ j, F j ⊆ B ∪ B' := by
    intro j t ht
    obtain ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩, rfl, _⟩ := (hF j t).1 ht
    · have := mem_symmDiff.1 hx
      simp only [slotType, Sum.elim_inl, mem_union]; tauto
    · exact mem_union_left _ (mem_inter.1 hx).1
  set X : Finset T := (symmDiff B B').filter fun t => ∃ h : t ∈ symmDiff B B', c (.inl ⟨t, h⟩) = 0 with hXdef
  have hXm : ∀ t, t ∈ X ↔ t ∈ symmDiff B B' ∧ t ∈ F 0 := by
    intro t
    rw [hXdef, mem_filter]
    exact ⟨fun ⟨h, h', h''⟩ => ⟨h, (hSF 0 t h').2 h''⟩, fun ⟨h, h'⟩ => ⟨h, h, (hSF 0 t h).1 h'⟩⟩
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · convert hFB 0 using 2
    ext t
    have h1 := @hZF 0 t
    have h2 := @hFsub 0 t
    rw [mem_union, hXm]
    simp only [mem_union, mem_symmDiff, mem_inter] at *
    tauto
  · convert hFB 1 using 2
    ext t
    have h1 := @hZF 1 t
    have h2 := @hFsub 1 t
    have h3 : t ∈ symmDiff B B' → (t ∈ F 1 ↔ t ∉ F 0) := by
      intro ht; rw [hSF 0 t ht, hSF 1 t ht]; omega
    rw [mem_union, mem_sdiff, hXm]
    simp only [mem_union, mem_symmDiff, mem_inter] at *
    tauto

/-! ### Systems -/

/-- Pairs of bases. -/
abbrev Pair (M : Matroid T) : Type := {b : Finset T × Finset T // M.IsBase (b.1 : Set T) ∧ M.IsBase (b.2 : Set T)}

/-- The slots of a system of nodes. -/
abbrev Port {W : Type} (β : W → Pair M) : Type := Σ w, Slot (β w).1.1 (β w).1.2

/-- The type of a slot of a system. -/
def portType {W : Type} (β : W → Pair M) : Port β → T := fun s => slotType s.2

/-- Every colour class at every node is independent. -/
def Proper {W : Type} [Finite W] (β : W → Pair M) (c : Port β → Fin 2) : Prop :=
  Allowed (indepSys M) (Sigma.fst : Port β → W) (portType β) c

/-- A proper colouring in which linked slots have different colours. -/
def Solves {W ι : Type} [Finite W] (β : W → Pair M) (p q : ι → Port β) (c : Port β → Fin 2) : Prop :=
  Proper β c ∧ ∀ i, c (p i) ≠ c (q i)

section
variable {W : Type} [Finite W] {β : W → Pair M}

theorem cnt_fibre (c : Port β → Fin 2) (w : W) (i : Fin 2) :
    cnt (portType β) (cls Sigma.fst c w i) =
      cnt slotType (cls (fun _ : Slot (β w).1.1 (β w).1.2 => ()) (fun s => c ⟨w, s⟩) () i) := by
  classical
  refine le_antisymm ?_ ?_
  · refine cnt_le_of_slot (fun e : Port β => if h : e.1 = w then some (h ▸ e.2) else none) ?_ ?_
    · rintro ⟨w', s⟩ he
      obtain ⟨h1, h2⟩ := mem_cls.1 he
      have h1 : w' = w := h1
      subst h1
      exact ⟨s, mem_cls.2 ⟨rfl, h2⟩, by simp, rfl⟩
    · rintro ⟨w₁, s₁⟩ ⟨w₂, s₂⟩ s h1 h2
      by_cases e1 : w₁ = w
      · by_cases e2 : w₂ = w
        · subst e1 e2
          simp only [dite_true, Option.some.injEq] at h1 h2
          rw [h1, h2]
        · simp [e2] at h2
      · simp [e1] at h1
  · exact cnt_le_of_injOn (fun s => ⟨w, s⟩) (fun s hs => mem_cls.2 ⟨rfl, (mem_cls.1 hs).2⟩)
      (fun s _ s' _ h => eq_of_heq (Sigma.mk.inj h).2) fun _ _ => rfl

theorem proper_iff {c : Port β → Fin 2} :
    Proper β c ↔ ∀ w, Allowed (indepSys M) (fun _ : Slot (β w).1.1 (β w).1.2 => ()) slotType fun s => c ⟨w, s⟩ := by
  constructor
  · rintro h w ⟨⟩ i; rw [← cnt_fibre]; exact h w i
  · intro h w i; rw [cnt_fibre]; exact h w () i

/-- The other colour. -/
def flip2 (i : Fin 2) : Fin 2 := 1 - i

theorem flip2_flip2 : ∀ i, flip2 (flip2 i) = i := by decide
theorem flip2_ne : ∀ i j, flip2 i ≠ flip2 j ↔ i ≠ j := by decide
theorem eq_flip2 : ∀ i j, i ≠ j ↔ i = flip2 j := by decide

theorem Proper.flip {c : Port β → Fin 2} (h : Proper β c) : Proper β fun s => flip2 (c s) := by
  intro w i
  have : cls Sigma.fst (fun s : Port β => flip2 (c s)) w i = cls Sigma.fst c w (flip2 i) := by
    ext s; rw [mem_cls, mem_cls]
    have : flip2 (c s) = i ↔ c s = flip2 i := by generalize c s = x; revert i x; decide
    rw [this]
  rw [this]; exact h w _

theorem Solves.flip {ι : Type} {p q : ι → Port β} {c : Port β → Fin 2} (h : Solves β p q c) :
    Solves β p q fun s => flip2 (c s) := ⟨h.1.flip, fun i => (flip2_ne _ _).2 (h.2 i)⟩

/-- The sign of a colour. -/
def sgn (i : Fin 2) : ℤ := if i = 0 then 1 else -1

theorem sgn_add_of_ne : ∀ i j : Fin 2, i ≠ j → sgn i + sgn j = 0 := by decide

/-- In a proper colouring both colours occur equally often. -/
theorem Proper.sum_sgn [Finite T] [inst : Fintype (Port β)] {c : Port β → Fin 2} (h : Proper β c) : ∑ s, sgn (c s) = 0 := by
  classical
  have := Fintype.ofFinite W
  obtain rfl : inst = Sigma.instFintype := Subsingleton.elim _ _
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun w _ => ?_
  have h := proper_iff.1 h w
  set B := (β w).1.1
  set B' := (β w).1.2
  obtain ⟨hB, hB'⟩ : M.IsBase (B : Set T) ∧ M.IsBase (B' : Set T) := (β w).2
  have hBB' : #B = #B' := by
    have := hB.ncard_eq_ncard_of_isBase hB'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  let F : Fin 2 → Finset (Slot B B') := fun i => cls (fun _ => ()) (fun s => c ⟨w, s⟩) () i
  have hle : ∀ i, #(F i) ≤ #B := by
    intro i
    obtain ⟨h1, h2⟩ := cnt_mem_indepSys.1 (h () i)
    obtain ⟨B₁, hB₁, hsub⟩ := h2.exists_isBase_superset
    have h3 := hB₁.ncard_eq_ncard_of_isBase hB
    have h4 := Set.ncard_le_ncard hsub (Set.toFinite B₁)
    rw [h1.ncard_image, Set.ncard_coe_finset, h3, Set.ncard_coe_finset] at h4
    exact h4
  have hsum : #(F 0) + #(F 1) = 2 * #B := by
    have h1 : F 0 ∪ F 1 = univ := by
      ext s; simp only [F, mem_union, mem_cls, true_and, mem_univ, iff_true]
      generalize c ⟨w, s⟩ = x; revert x; decide
    have h2 : Disjoint (F 0) (F 1) := by
      rw [disjoint_left]; intro s hs hs'
      have := (mem_cls.1 hs).2.symm.trans (mem_cls.1 hs').2
      cases this
    rw [← card_union_of_disjoint h2, h1, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_bool]
    have h3 := card_union_add_card_inter B B'
    have h4 : #(symmDiff B B') + #(B ∩ B') = #(B ∪ B') := by
      rw [symmDiff_eq_sup_sdiff_inf]
      exact card_sdiff_add_card_eq_card (inter_subset_union)
    omega
  have e : ∀ s : Slot B B', sgn (c ⟨w, s⟩) = (if s ∈ F 0 then 1 else 0) - (if s ∈ F 1 then 1 else 0) := by
    intro s; simp only [F, mem_cls, true_and]
    generalize c ⟨w, s⟩ = x; revert x; decide
  have h1 := hle 0
  have h2 := hle 1
  calc ∑ s : Slot B B', sgn (c ⟨w, s⟩) = (#(F 0) : ℤ) - #(F 1) := by
        rw [sum_congr rfl fun s _ => e s, sum_sub_distrib]; simp
    _ = 0 := by omega

/-- If all slots but four are linked in pairs, two equal colours among the four force the other two. -/
theorem Solves.four [Finite T] {ι : Type} [Finite ι] {p q : ι → Port β} {P : Fin 4 → Port β}
    (hb : Function.Bijective (Sum.elim (Sum.elim p q) P)) {c : Port β → Fin 2} (h : Solves β p q c)
    (h01 : c (P 0) = c (P 1)) : c (P 2) = c (P 3) ∧ c (P 0) ≠ c (P 2) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite W
  have h1 := h.1.sum_sgn
  rw [← (Equiv.ofBijective _ hb).sum_comp] at h1
  simp only [Fintype.sum_sum_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr] at h1
  rw [← sum_add_distrib, sum_eq_zero fun i _ => sgn_add_of_ne _ _ (h.2 i), Fin.sum_univ_four] at h1
  revert h1 h01
  generalize c (P 0) = x₀; generalize c (P 1) = x₁; generalize c (P 2) = x₂; generalize c (P 3) = x₃
  revert x₀ x₁ x₂ x₃; decide

end

end Trailcore
