import Trailcore.Slots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Transducers

The gadget in the proofs of Theorems 10 and 15. For vectors `P`, `P₁` of a constraint `D` such that `n P`
and `(n-1) P + P₁` have only the obvious decompositions into `n` members of `D`, the vertices with these
two stars force one colour on all their free edges. If there are at least three free edges, property
`K_n` fails.
-/

namespace Trailcore

variable {T : Type}

theorem cnt_apply_sum {S : Type*} [Finite S] {n : ℕ} (τ : S → T) (c : S → Fin n) (t : T) :
    ∑ i, cnt τ (cls (fun _ : S => ()) c () i) t = {s | τ s = t}.ncard := by
  classical
  have := Fintype.ofFinite S
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cnt]
  congr 1
  ext s; simp only [Finset.mem_filter, mem_cls, Finset.mem_univ, true_and]; tauto

/-- Colourings with prescribed class vectors exist if the vectors add up to the star. -/
theorem exists_colouring {S : Type*} [Finite S] {n : ℕ} (τ : S → T) (x : Fin n → T → ℕ)
    (hx : ∀ t, ∑ i, x i t = {s | τ s = t}.ncard) :
    ∃ c : S → Fin n, ∀ i, cnt τ (cls (fun _ : S => ()) c () i) = x i := by
  classical
  have := Fintype.ofFinite S
  -- number the slots of every type
  have he : ∀ t, Nonempty ({s // τ s = t} ≃ Σ i : Fin n, Fin (x i t)) := by
    intro t
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [hx t, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.refl _)
  let e := fun t => (he t).some
  refine ⟨fun s => (e (τ s) ⟨s, rfl⟩).1, fun i => ?_⟩
  funext t
  have key : ∀ s (h : τ s = t), (e (τ s) ⟨s, rfl⟩).1 = (e t ⟨s, h⟩).1 := by
    intro s h; subst h; rfl
  have h1 : cnt τ (cls (fun _ : S => ()) (fun s => (e (τ s) ⟨s, rfl⟩).1) () i) t =
      (Finset.univ : Finset (Fin (x i t))).card := by
    simp only [cnt]
    refine (Finset.card_bij (fun k _ => ((e t).symm ⟨i, k⟩ : S)) ?_ ?_ ?_).symm
    · intro k _
      have h := ((e t).symm ⟨i, k⟩).2
      rw [Finset.mem_filter, mem_cls]
      refine ⟨⟨rfl, ?_⟩, h⟩
      rw [key _ h]; simp
    · intro k _ k' _ h
      have := (e t).symm.injective (Subtype.ext h)
      simpa using this
    · intro s hs
      rw [Finset.mem_filter, mem_cls] at hs
      obtain ⟨⟨_, h1⟩, h2⟩ := hs
      rw [key s h2] at h1
      subst h1
      exact ⟨(e t ⟨s, h2⟩).2, Finset.mem_univ _, by simp⟩
  rw [h1, Finset.card_univ, Fintype.card_fin]

/-- The class vector at a vertex depends only on the star. -/
theorem cnt_cls_star {S S' V : Type} [Finite S] [Finite S'] {n : ℕ} (f : S → V) (v : V) (g : S' → S)
    (hg : Function.Injective g) (hf : ∀ s, f s = v ↔ ∃ a, g a = s) (τ : S → T) (c : S → Fin n) (k : Fin n) :
    cnt τ (cls f c v k) = cnt (τ ∘ g) (cls (fun _ => ()) (c ∘ g) () k) := by
  have : cls f c v k = (cls (fun _ => ()) (c ∘ g) () k).map ⟨g, hg⟩ := by
    ext s; rw [mem_cls, Finset.mem_map, hf]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, mem_cls.2 ⟨rfl, h⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (mem_cls.1 ha).2⟩
  rw [this, cnt_map]; rfl

/-- `n P` and `(n-1) P + P₁` have only the obvious decompositions into `n` members of `D`. -/
structure IsRigid (D : Set (T → ℕ)) (n : ℕ) (P P₁ : T → ℕ) : Prop where
  mem : P ∈ D
  mem₁ : P₁ ∈ D
  /-- decompositions of `n P` -/
  rigid : ∀ x : Fin n → T → ℕ, (∀ i, x i ∈ D) → (∀ t, ∑ i, x i t = n * P t) → ∀ i, x i = P
  /-- decompositions of `(n-1) P + P₁` -/
  rigid₁ : ∀ x : Fin n → T → ℕ, (∀ i, x i ∈ D) → (∀ t, ∑ i, x i t + P t = n * P t + P₁ t) →
    ∃ j, ∀ i, i ≠ j → x i = P

section gadget
variable {n : ℕ} (P P₁ : T → ℕ)

/-- The edges between the two vertices of a transducer. -/
abbrev Bundle (n : ℕ) (P P₁ : T → ℕ) := Σ t, Fin (n * P t - (P t - P₁ t))
/-- Free slots at the first vertex, whose star is `(n-1) P + P₁`. -/
abbrev FreeA (P P₁ : T → ℕ) := Σ t, Fin (P₁ t - P t)
/-- Free slots at the second vertex, whose star is `n P`. -/
abbrev FreeB (P P₁ : T → ℕ) := Σ t, Fin (P t - P₁ t)

/-- Slots of the first vertex. -/
abbrev SlotA (n : ℕ) (P P₁ : T → ℕ) := Bundle n P P₁ ⊕ FreeA P P₁
/-- Slots of the second vertex. -/
abbrev SlotB (n : ℕ) (P P₁ : T → ℕ) := Bundle n P P₁ ⊕ FreeB P P₁

variable {P P₁}

/-- Types of the slots. -/
def typeA : SlotA n P P₁ → T := Sum.elim Sigma.fst Sigma.fst
/-- Types of the slots. -/
def typeB : SlotB n P P₁ → T := Sum.elim Sigma.fst Sigma.fst

theorem ncard_sigma {k : T → ℕ} (t : T) : {s : Σ t, Fin (k t) | s.1 = t}.ncard = k t := by
  have : {s : Σ t, Fin (k t) | s.1 = t} = (Sigma.mk t) '' (Set.univ : Set (Fin (k t))) := by
    ext ⟨u, x⟩
    simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
    constructor
    · rintro rfl; exact ⟨x, rfl⟩
    · rintro ⟨y, h⟩; exact (congrArg Sigma.fst h).symm
  rw [this, Set.ncard_image_of_injective _ sigma_mk_injective, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem ncard_sum_type {A B : Type*} [Finite A] [Finite B] (f : A → T) (g : B → T) (t : T) :
    {s : A ⊕ B | Sum.elim f g s = t}.ncard = {a | f a = t}.ncard + {b | g b = t}.ncard := by
  have : {s : A ⊕ B | Sum.elim f g s = t} = Sum.inl '' {a | f a = t} ∪ Sum.inr '' {b | g b = t} := by
    ext (a | b) <;> simp
  rw [this, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; cases h

variable [Finite T]

theorem star_A (hn : 1 ≤ n) (t : T) :
    {s : SlotA n P P₁ | typeA s = t}.ncard + P t = n * P t + P₁ t := by
  have h1 : {s : SlotA n P P₁ | typeA s = t}.ncard = (n * P t - (P t - P₁ t)) + (P₁ t - P t) := by
    unfold typeA; rw [ncard_sum_type, ncard_sigma, ncard_sigma]
  have h2 : P t ≤ n * P t := Nat.le_mul_of_pos_left _ hn
  omega

theorem star_B (hn : 1 ≤ n) (t : T) : {s : SlotB n P P₁ | typeB s = t}.ncard = n * P t := by
  have h1 : {s : SlotB n P P₁ | typeB s = t}.ncard = (n * P t - (P t - P₁ t)) + (P t - P₁ t) := by
    unfold typeB; rw [ncard_sum_type, ncard_sigma, ncard_sigma]
  have h2 : P t ≤ n * P t := Nat.le_mul_of_pos_left _ hn
  omega

omit [Finite T] in
/-- A class of a star of the form `A ⊕ F` splits. -/
theorem cnt_sum_split {A F : Type} [Finite A] [Finite F] (f : A → T) (g : F → T) (c : A ⊕ F → Fin n) (i : Fin n)
    (t : T) : cnt (Sum.elim f g) (cls (fun _ => ()) c () i) t =
      {x : A | f x = t ∧ c (.inl x) = i}.ncard + {a : F | g a = t ∧ c (.inr a) = i}.ncard := by
  classical
  have e1 : cnt (Sum.elim f g) (cls (fun _ => ()) c () i) t =
      {s : A ⊕ F | Sum.elim f g s = t ∧ c s = i}.ncard := by
    simp only [cnt]
    rw [← Set.ncard_coe_finset]
    congr 1; ext s; simp only [Finset.coe_filter, mem_cls, Set.mem_ofPred_eq, true_and]; tauto
  have e2 : {s : A ⊕ F | Sum.elim f g s = t ∧ c s = i} =
      Sum.inl '' {x : A | f x = t ∧ c (.inl x) = i} ∪ Sum.inr '' {a : F | g a = t ∧ c (.inr a) = i} := by
    ext (a | b) <;> simp
  rw [e1, e2, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]
  rw [Set.disjoint_left]
  rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; cases h

omit [Finite T] in
theorem cnt_unit {A : Type} [Finite A] (f : A → T) (c : A → Fin n) (i : Fin n) (t : T) :
    cnt f (cls (fun _ => ()) c () i) t = {x : A | f x = t ∧ c x = i}.ncard := by
  classical
  simp only [cnt]
  rw [← Set.ncard_coe_finset]
  congr 1; ext s; simp only [Finset.coe_filter, mem_cls, Set.mem_ofPred_eq, true_and]; tauto

/-- **All free edges of a transducer have the same colour.** -/
theorem IsRigid.free_colour {D : Set (T → ℕ)} (h : IsRigid D n P P₁) (hn : 1 ≤ n)
    (c : SlotA n P P₁ → Fin n) (d : SlotB n P P₁ → Fin n)
    (hc : ∀ i, cnt typeA (cls (fun _ => ()) c () i) ∈ D)
    (hd : ∀ i, cnt typeB (cls (fun _ => ()) d () i) ∈ D) (hcd : ∀ x, c (.inl x) = d (.inl x)) :
    ∃ j, (∀ a, c (.inr a) = j) ∧ ∀ b, d (.inr b) = j := by
  classical
  have hB := h.rigid _ hd fun t => by rw [cnt_apply_sum, star_B hn]
  obtain ⟨j, hj⟩ := h.rigid₁ _ hc fun t => by rw [cnt_apply_sum, star_A hn]
  have key : ∀ i, i ≠ j → ∀ t, {a : FreeA P P₁ | a.1 = t ∧ c (.inr a) = i}.ncard =
      {b : FreeB P P₁ | b.1 = t ∧ d (.inr b) = i}.ncard := by
    intro i hi t
    have h1 : cnt typeA (cls (fun _ => ()) c () i) t = P t := congrFun (hj i hi) t
    have h2 : cnt typeB (cls (fun _ => ()) d () i) t = P t := congrFun (hB i) t
    have h3 : cnt typeA (cls (fun _ => ()) c () i) t = _ := cnt_sum_split Sigma.fst (Sigma.fst : FreeA P P₁ → T) c i t
    have h4 : cnt typeB (cls (fun _ => ()) d () i) t = _ := cnt_sum_split Sigma.fst (Sigma.fst : FreeB P P₁ → T) d i t
    have h5 : {x : Bundle n P P₁ | x.1 = t ∧ c (.inl x) = i} = {x | x.1 = t ∧ d (.inl x) = i} := by
      ext x; simp only [Set.mem_ofPred_eq, hcd]
    rw [h5] at h3
    have h6 := h1.symm.trans h3
    have h7 := h2.symm.trans h4
    exact Nat.add_left_cancel (h6.symm.trans h7)
  refine ⟨j, fun a => ?_, fun b => ?_⟩
  · by_contra hne
    have h1 := key _ hne a.1
    have h2 : {b : FreeB P P₁ | b.1 = a.1 ∧ d (.inr b) = c (.inr a)} = ∅ := by
      ext ⟨t, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      have := a.2.2; have := k.2; omega
    rw [h2, Set.ncard_empty, Set.ncard_eq_zero] at h1
    exact (Set.eq_empty_iff_forall_notMem.1 h1 a) ⟨rfl, rfl⟩
  · by_contra hne
    have h1 := (key _ hne b.1).symm
    have h2 : {a : FreeA P P₁ | a.1 = b.1 ∧ c (.inr a) = d (.inr b)} = ∅ := by
      ext ⟨t, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      have := b.2.2; have := k.2; omega
    rw [h2, Set.ncard_empty, Set.ncard_eq_zero] at h1
    exact (Set.eq_empty_iff_forall_notMem.1 h1 b) ⟨rfl, rfl⟩

/-- Every colour occurs on the free edges in some proper colouring of a transducer. -/
theorem exists_transducer_colouring (hn : 1 ≤ n) (σ : Fin n) :
    ∃ (c : SlotA n P P₁ → Fin n) (d : SlotB n P P₁ → Fin n), (∀ x, c (.inl x) = d (.inl x)) ∧
      (∀ a, c (.inr a) = σ) ∧ (∀ b, d (.inr b) = σ) ∧
      (∀ i, cnt typeA (cls (fun _ => ()) c () i) = if i = σ then P₁ else P) ∧
      ∀ i, cnt typeB (cls (fun _ => ()) d () i) = P := by
  classical
  obtain ⟨b, hb⟩ := exists_colouring (Sigma.fst : Bundle n P P₁ → T)
    (fun i t => if i = σ then P t - (P t - P₁ t) else P t) (fun t => by
      rw [ncard_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
      rw [Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)]
      simp only [ite_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega)
  have hb' : ∀ i t, {x : Bundle n P P₁ | x.1 = t ∧ b x = i}.ncard =
      if i = σ then P t - (P t - P₁ t) else P t := fun i t => by
    rw [← cnt_unit]; exact congrFun (hb i) t
  have hF : ∀ (k : T → ℕ) (i : Fin n) (t : T),
      {a : Σ t, Fin (k t) | a.1 = t ∧ σ = i}.ncard = if i = σ then k t else 0 := by
    intro k i t
    by_cases h : i = σ
    · subst h; simp only [and_true, ite_true]; exact ncard_sigma t
    · have : ∀ a : Σ t, Fin (k t), ¬ (a.1 = t ∧ σ = i) := fun a h' => h h'.2.symm
      simp [h, this]
  refine ⟨Sum.elim b fun _ => σ, Sum.elim b fun _ => σ, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i => funext fun t => ?_, fun i => funext fun t => ?_⟩
  · unfold typeA
    rw [cnt_sum_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hb', hF fun t => P₁ t - P t]
    split_ifs <;> omega
  · unfold typeB
    rw [cnt_sum_split]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hb', hF fun t => P t - P₁ t]
    split_ifs <;> omega

end gadget

section chain
variable [Finite T] [DecidableEq T] {D : Set (T → ℕ)} {n : ℕ} {P P₁ : T → ℕ}

/-- The type of a slot of either vertex. -/
def typeAB : SlotA n P P₁ ⊕ SlotB n P P₁ → T := Sum.elim typeA typeB

/-- A free slot of either vertex. -/
def free : FreeA P P₁ ⊕ FreeB P P₁ → SlotA n P P₁ ⊕ SlotB n P P₁ := Sum.map Sum.inr Sum.inr

omit [Finite T] [DecidableEq T] in
theorem free_injective : Function.Injective (free : FreeA P P₁ ⊕ FreeB P P₁ → SlotA n P P₁ ⊕ SlotB n P P₁) :=
  Sum.map_injective.2 ⟨Sum.inr_injective, Sum.inr_injective⟩

end chain

end Trailcore
