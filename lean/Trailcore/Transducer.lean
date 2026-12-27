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
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf]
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

/-- **All free edges of a transducer have the same colour.** -/
theorem IsRigid.free_colour {D : Set (T → ℕ)} (h : IsRigid D n P P₁) (hn : 1 ≤ n)
    (c : SlotA n P P₁ → Fin n) (d : SlotB n P P₁ → Fin n)
    (hc : ∀ i, cnt typeA (cls (fun _ => ()) c () i) ∈ D)
    (hd : ∀ i, cnt typeB (cls (fun _ => ()) d () i) ∈ D) (hcd : ∀ x, c (.inl x) = d (.inl x)) :
    ∃ j, (∀ a, c (.inr a) = j) ∧ ∀ b, d (.inr b) = j := by
  classical
  have hB := h.rigid _ hd fun t => by rw [cnt_apply_sum, star_B hn]
  obtain ⟨j, hj⟩ := h.rigid₁ _ hc fun t => by rw [cnt_apply_sum, star_A hn]
  -- a class splits into bundle and free slots
  have split : ∀ {F : Type} [Finite F] (g : F → T) (c : Bundle n P P₁ ⊕ F → Fin n) (i : Fin n) (t : T),
      cnt (Sum.elim Sigma.fst g) (cls (fun _ => ()) c () i) t =
        {x : Bundle n P P₁ | x.1 = t ∧ c (.inl x) = i}.ncard + {a : F | g a = t ∧ c (.inr a) = i}.ncard := by
    intro F _ g c i t
    have e1 : cnt (Sum.elim Sigma.fst g) (cls (fun _ => ()) c () i) t =
        {s : Bundle n P P₁ ⊕ F | Sum.elim Sigma.fst g s = t ∧ c s = i}.ncard := by
      simp only [cnt]
      rw [← Set.ncard_coe_finset]
      congr 1; ext s; simp only [Finset.coe_filter, mem_cls, Set.mem_ofPred_eq, true_and]; tauto
    have e2 : {s : Bundle n P P₁ ⊕ F | Sum.elim Sigma.fst g s = t ∧ c s = i} =
        Sum.inl '' {x : Bundle n P P₁ | x.1 = t ∧ c (.inl x) = i} ∪
          Sum.inr '' {a : F | g a = t ∧ c (.inr a) = i} := by
      ext (a | b) <;> simp
    rw [e1, e2, Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩; cases h
  have key : ∀ i, i ≠ j → ∀ t, {a : FreeA P P₁ | a.1 = t ∧ c (.inr a) = i}.ncard =
      {b : FreeB P P₁ | b.1 = t ∧ d (.inr b) = i}.ncard := by
    intro i hi t
    have h1 : cnt typeA (cls (fun _ => ()) c () i) t = P t := congrFun (hj i hi) t
    have h2 : cnt typeB (cls (fun _ => ()) d () i) t = P t := congrFun (hB i) t
    have h3 : cnt typeA (cls (fun _ => ()) c () i) t = _ := split (Sigma.fst : FreeA P P₁ → T) c i t
    have h4 : cnt typeB (cls (fun _ => ()) d () i) t = _ := split (Sigma.fst : FreeB P P₁ → T) d i t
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

/-- **The chain of transducers.** If a transducer has three different free slots, property `K_n`
fails. -/
theorem IsRigid.not_konigN (h : IsRigid D n P P₁) (hD : IsLowerSet D) (hfin : D.Finite)
    (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n) (α β γ : FreeA P P₁ ⊕ FreeB P P₁) (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) : ¬ KonigN D n := by
  classical
  intro hK
  -- the largest number `m` of equal elements that fit together
  set i := typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁) with hi
  obtain ⟨m, hmD, hm'⟩ : ∃ m, Pi.single i m ∈ D ∧ Pi.single i (m + 1) ∉ D := by
    by_contra hcon
    push Not at hcon
    have h0 : (Pi.single i 0 : T → ℕ) ∈ D := by
      rw [Pi.single_zero]; exact hD (fun _ => Nat.zero_le _) (hunit i)
    have hall : ∀ m, (Pi.single i m : T → ℕ) ∈ D := fun m => Nat.rec h0 (fun m hm => hcon m hm) m
    have : Set.Infinite D := Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ => (Pi.single i m : T → ℕ)) (fun a b h => Pi.single_injective i h) hall
    exact this hfin
  have hn1 : 1 ≤ n := by omega
  have hz : 0 < n := by omega
  -- prescribed colourings of the two stars
  obtain ⟨cA, hcA⟩ := exists_colouring (typeA (n := n) (P := P) (P₁ := P₁))
    (fun j => if j = ⟨0, hz⟩ then P₁ else P) (fun t => by
      have h1 := star_A (n := n) (P := P) (P₁ := P₁) hn1 t
      have h2 : ∑ j : Fin n, (if j = ⟨0, hz⟩ then P₁ else P) t + P t = n * P t + P₁ t := by
        have : ∀ j : Fin n, (if j = ⟨0, hz⟩ then P₁ else P) t = if j = ⟨0, hz⟩ then P₁ t else P t := by
          intro j; split_ifs <;> rfl
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          Finset.filter_eq' _ _, ite_eq_left (Finset.mem_univ _), Finset.card_singleton, Finset.filter_ne',
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp only [smul_eq_mul, one_mul]
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega)
  obtain ⟨cB, hcB⟩ := exists_colouring (typeB (n := n) (P := P) (P₁ := P₁)) (fun _ => P) (fun t => by
      rw [star_B hn1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  -- slots of the whole graph: `m + 1` pairs of transducers of both kinds and one collecting vertex
  let AB := SlotA n P P₁ ⊕ SlotB n P P₁
  let SL := Fin (m + 1) × AB
  let SR := (Fin (m + 1) × AB) ⊕ Fin (m + 1)
  let side : AB → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let col : AB → Fin n := Sum.elim cA cB
  let vL : SL → Fin (m + 1) × Bool := fun s => (s.1, side s.2)
  let vR : SR → (Fin (m + 1) × Bool) ⊕ Unit := Sum.elim (fun s => .inl (s.1, side s.2)) (fun _ => .inr ())
  let τL : SL → T := fun s => typeAB s.2
  let τR : SR → T := Sum.elim (fun s => typeAB s.2) (fun _ => i)
  let r : SR → Fin n := Sum.elim (fun s => col s.2) (fun k => if (k : ℕ) = m then ⟨1, hn⟩ else ⟨0, hz⟩)
  let MM := (Fin (m + 1) × Bundle n P P₁) ⊕ (Fin (m + 1) × Bundle n P P₁) ⊕ Fin (m + 1) ⊕ Fin m ⊕ Fin (m + 1)
  let mL : MM → SL := Sum.elim (fun x => (x.1, .inl (.inl x.2))) (Sum.elim (fun x => (x.1, .inr (.inl x.2)))
    (Sum.elim (fun j => (j, free α)) (Sum.elim (fun j => (j.castSucc, free β)) (fun j => (j, free γ)))))
  let mR : MM → SR := Sum.elim (fun x => .inl (x.1, .inr (.inl x.2)))
    (Sum.elim (fun x => .inl (x.1, .inl (.inl x.2)))
    (Sum.elim (fun j => .inl (j, free α)) (Sum.elim (fun j => .inl (j.succ, free β)) (fun j => .inr j))))
  have hfree : ∀ x y : FreeA P P₁ ⊕ FreeB P P₁, (free x : AB) = free y → x = y := fun x y h =>
    free_injective h
  have hbA : ∀ (x : Bundle n P P₁) y, (Sum.inl (Sum.inl x) : AB) ≠ free y := by
    rintro x (y | y) h <;> simp [free] at h
  have hbB : ∀ (x : Bundle n P P₁) y, (Sum.inr (Sum.inl x) : AB) ≠ free y := by
    rintro x (y | y) h <;> simp [free] at h
  have hmL : Function.Injective mL := by
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | j | j) (⟨k, y⟩ | ⟨k, y⟩ | k | k | k) h <;>
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h <;> simp only [mL, Sum.elim_inl, Sum.elim_inr] at h1 h2
    · rw [h1, Sum.inl_injective (Sum.inl_injective h2)]
    · cases h2
    · exact absurd h2 (hbA _ _)
    · exact absurd h2 (hbA _ _)
    · exact absurd h2 (hbA _ _)
    · cases h2
    · rw [h1, Sum.inl_injective (Sum.inr_injective h2)]
    · exact absurd h2 (hbB _ _)
    · exact absurd h2 (hbB _ _)
    · exact absurd h2 (hbB _ _)
    · exact absurd h2.symm (hbA _ _)
    · exact absurd h2.symm (hbB _ _)
    · rw [h1]
    · exact absurd (hfree _ _ h2) hαβ
    · exact absurd (hfree _ _ h2) hαγ
    · exact absurd h2.symm (hbA _ _)
    · exact absurd h2.symm (hbB _ _)
    · exact absurd (hfree _ _ h2).symm hαβ
    · rw [Fin.castSucc_injective _ h1]
    · exact absurd (hfree _ _ h2) hβγ
    · exact absurd h2.symm (hbA _ _)
    · exact absurd h2.symm (hbB _ _)
    · exact absurd (hfree _ _ h2).symm hαγ
    · exact absurd (hfree _ _ h2).symm hβγ
    · rw [h1]
  have pr : ∀ {j k : Fin (m + 1)} {u v : AB}, (.inl (j, u) : SR) = .inl (k, v) → j = k ∧ u = v :=
    fun h => Prod.ext_iff.1 (Sum.inl_injective h)
  have hmR : Function.Injective mR := by
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | j | j) (⟨k, y⟩ | ⟨k, y⟩ | k | k | k) h
    · exact congrArg Sum.inl (Prod.ext (pr h).1 (Sum.inl_injective (Sum.inr_injective (pr h).2)))
    · cases (pr h).2
    · exact absurd (pr h).2 (hbB _ _)
    · exact absurd (pr h).2 (hbB _ _)
    · cases h
    · cases (pr h).2
    · exact congrArg (fun x => Sum.inr (Sum.inl x))
        (Prod.ext (pr h).1 (Sum.inl_injective (Sum.inl_injective (pr h).2)))
    · exact absurd (pr h).2 (hbA _ _)
    · exact absurd (pr h).2 (hbA _ _)
    · cases h
    · exact absurd (pr h).2.symm (hbB _ _)
    · exact absurd (pr h).2.symm (hbA _ _)
    · rw [(pr h).1]
    · exact absurd (hfree _ _ (pr h).2) hαβ
    · cases h
    · exact absurd (pr h).2.symm (hbB _ _)
    · exact absurd (pr h).2.symm (hbA _ _)
    · exact absurd (hfree _ _ (pr h).2).symm hαβ
    · rw [Fin.succ_injective _ (pr h).1]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [Sum.inr_injective h]
  have hm : ∀ x, τL (mL x) = τR (mR x) := by
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | j | j) <;> rfl
  -- a class at a vertex of a transducer is a class of the star
  have classA : ∀ {S V : Type} [Finite S] (f : S → V) (v : V) (g : SlotA n P P₁ → S)
      (_ : Function.Injective g) (_ : ∀ s, f s = v ↔ ∃ a, g a = s) (τ : S → T) (_ : ∀ a, τ (g a) = typeA a)
      (c : S → Fin n) (k : Fin n), cnt τ (cls f c v k) = cnt typeA (cls (fun _ => ()) (c ∘ g) () k) := by
    intro S V _ f v g hg hf τ hτ c k
    have : cls f c v k = (cls (fun _ => ()) (c ∘ g) () k).map ⟨g, hg⟩ := by
      ext s; rw [mem_cls, Finset.mem_map, hf]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, mem_cls.2 ⟨rfl, h⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (mem_cls.1 ha).2⟩
    rw [this, cnt_map]; exact cnt_congr fun a _ => hτ a
  have classB : ∀ {S V : Type} [Finite S] (f : S → V) (v : V) (g : SlotB n P P₁ → S)
      (_ : Function.Injective g) (_ : ∀ s, f s = v ↔ ∃ a, g a = s) (τ : S → T) (_ : ∀ a, τ (g a) = typeB a)
      (c : S → Fin n) (k : Fin n), cnt τ (cls f c v k) = cnt typeB (cls (fun _ => ()) (c ∘ g) () k) := by
    intro S V _ f v g hg hf τ hτ c k
    have : cls f c v k = (cls (fun _ => ()) (c ∘ g) () k).map ⟨g, hg⟩ := by
      ext s; rw [mem_cls, Finset.mem_map, hf]
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, mem_cls.2 ⟨rfl, h⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (mem_cls.1 ha).2⟩
    rw [this, cnt_map]; exact cnt_congr fun a _ => hτ a
  -- the vertices of the graph
  have vLA : ∀ j s, vL s = (j, true) ↔ ∃ a : SlotA n P P₁, ((j, .inl a) : SL) = s := by
    rintro j ⟨k, a | a⟩
    · refine ⟨fun h => ⟨a, Prod.ext (Prod.ext_iff.1 h).1.symm rfl⟩, ?_⟩
      rintro ⟨_, h⟩; cases h; rfl
    · refine ⟨fun h => absurd (Prod.ext_iff.1 h).2 Bool.false_ne_true, ?_⟩
      rintro ⟨_, h⟩; cases h
  have vLB : ∀ j s, vL s = (j, false) ↔ ∃ a : SlotB n P P₁, ((j, .inr a) : SL) = s := by
    rintro j ⟨k, a | a⟩
    · refine ⟨fun h => absurd (Prod.ext_iff.1 h).2.symm Bool.false_ne_true, ?_⟩
      rintro ⟨_, h⟩; cases h
    · refine ⟨fun h => ⟨a, Prod.ext (Prod.ext_iff.1 h).1.symm rfl⟩, ?_⟩
      rintro ⟨_, h⟩; cases h; rfl
  have vRA : ∀ j s, vR s = .inl (j, true) ↔ ∃ a : SlotA n P P₁, (.inl (j, .inl a) : SR) = s := by
    rintro j (s | k)
    · exact ⟨fun h => ((vLA j s).1 (Sum.inl_injective h)).imp fun _ h => congrArg _ h,
        fun ⟨a, h⟩ => congrArg _ ((vLA j s).2 ⟨a, Sum.inl_injective h⟩)⟩
    · exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  have vRB : ∀ j s, vR s = .inl (j, false) ↔ ∃ a : SlotB n P P₁, (.inl (j, .inr a) : SR) = s := by
    rintro j (s | k)
    · exact ⟨fun h => ((vLB j s).1 (Sum.inl_injective h)).imp fun _ h => congrArg _ h,
        fun ⟨a, h⟩ => congrArg _ ((vLB j s).2 ⟨a, Sum.inl_injective h⟩)⟩
    · exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
  have iLA : ∀ j, Function.Injective fun a : SlotA n P P₁ => ((j, .inl a) : SL) := fun j a b h =>
    Sum.inl_injective (Prod.ext_iff.1 h).2
  have iLB : ∀ j, Function.Injective fun a : SlotB n P P₁ => ((j, .inr a) : SL) := fun j a b h =>
    Sum.inr_injective (Prod.ext_iff.1 h).2
  have iRA : ∀ j, Function.Injective fun a : SlotA n P P₁ => (.inl (j, .inl a) : SR) := fun j a b h =>
    iLA j (Sum.inl_injective h)
  have iRB : ∀ j, Function.Injective fun a : SlotB n P P₁ => (.inl (j, .inr a) : SR) := fun j a b h =>
    iLB j (Sum.inl_injective h)
  have hAD : ∀ k, cnt typeA (cls (fun _ => ()) cA () k) ∈ D := by
    intro k; rw [hcA]; split_ifs; exacts [h.mem₁, h.mem]
  have hBD : ∀ k, cnt typeB (cls (fun _ => ()) cB () k) ∈ D := by
    intro k; rw [hcB]; exact h.mem
  have hl : Allowed D vL τL (fun s => col s.2) := by
    rintro ⟨j, _ | _⟩ k
    · rw [classB vL (j, false) _ (iLB j) (vLB j) τL (fun _ => rfl)]; exact hBD k
    · rw [classA vL (j, true) _ (iLA j) (vLA j) τL (fun _ => rfl)]; exact hAD k
  -- the classes of the collecting vertex
  have hzc : ∀ (c : SR → Fin n) (k : Fin n), cnt τR (cls vR c (.inr ()) k) =
      Pi.single i (Finset.univ.filter fun j : Fin (m + 1) => c (.inr j) = k).card := by
    intro c k
    funext t
    have h0 : cnt τR (cls vR c (.inr ()) k) t = ((cls vR c (.inr ()) k).filter (τR · = t)).card := by
      unfold cnt; congr!
    rw [h0]
    by_cases ht : t = i
    · subst ht
      rw [Pi.single_eq_same]
      refine Finset.card_bij' (fun s _ => Sum.elim (fun s => s.1) id s) (fun j _ => .inr j) ?_ ?_ ?_ ?_
      · rintro (s | j) hs
        · cases (mem_cls.1 (Finset.mem_filter.1 hs).1).1
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_cls.1 (Finset.mem_filter.1 hs).1).2⟩
      · intro j hj
        exact Finset.mem_filter.2 ⟨mem_cls.2 ⟨rfl, (Finset.mem_filter.1 hj).2⟩, rfl⟩
      · rintro (s | j) hs
        · cases (mem_cls.1 (Finset.mem_filter.1 hs).1).1
        · rfl
      · intro j _; rfl
    · rw [Pi.single_eq_of_ne ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro (s | j) hs
      · cases (mem_cls.1 hs).1
      · exact fun h => ht h.symm
  have hr : Allowed D vR τR r := by
    rintro (⟨j, _ | _⟩ | ⟨⟩) k
    · rw [classB vR (.inl (j, false)) _ (iRB j) (vRB j) τR (fun _ => rfl)]; exact hBD k
    · rw [classA vR (.inl (j, true)) _ (iRA j) (vRA j) τR (fun _ => rfl)]; exact hAD k
    · rw [hzc]
      by_cases hk : k = ⟨1, hn⟩
      · have : (Finset.univ.filter fun j : Fin (m + 1) => r (.inr j) = k).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          have h1 := (Finset.mem_filter.1 ha).2
          have h2 := (Finset.mem_filter.1 hb).2
          have aux : ∀ j : Fin (m + 1), r (.inr j) = k → (j : ℕ) = m := by
            intro j hj; by_contra hne
            simp only [r, Sum.elim_inr, hne, ite_false, hk, Fin.mk.injEq] at hj
            exact absurd hj (by decide)
          exact Fin.ext ((aux a h1).trans (aux b h2).symm)
        exact hD (Pi.single_mono (f := fun _ => ℕ) i this) (hunit i)
      · have : (Finset.univ.filter fun j : Fin (m + 1) => r (.inr j) = k).card ≤ m := by
          have hlt : (Finset.univ.filter fun j : Fin (m + 1) => r (.inr j) = k).card <
              (Finset.univ : Finset (Fin (m + 1))).card := by
            refine Finset.card_lt_card (Finset.filter_ssubset.2 ⟨Fin.last m, Finset.mem_univ _, ?_⟩)
            intro h; apply hk; rw [← h]; simp [r]
          rw [Finset.card_univ, Fintype.card_fin] at hlt; omega
        exact hD (Pi.single_mono (f := fun _ => ℕ) i this) hmD
  obtain ⟨c, d, hc, hd, hcd⟩ := hK.slots hD vL vR τL τR mL mR hmL hmR hm _ r hl hr
  -- one colour for every transducer
  have hs : ∀ j, ∃ k, (∀ a, c (j, .inl (.inr a)) = k) ∧ ∀ b, d (.inl (j, .inr (.inr b))) = k := by
    intro j
    refine h.free_colour hn1 (fun a => c (j, .inl a)) (fun b => d (.inl (j, .inr b))) (fun k => ?_)
      (fun k => ?_) (fun x => hcd (.inl (j, x)))
    · have := hc (j, true) k
      rwa [classA vL (j, true) _ (iLA j) (vLA j) τL (fun _ => rfl)] at this
    · have := hd (.inl (j, false)) k
      rwa [classB vR (.inl (j, false)) _ (iRB j) (vRB j) τR (fun _ => rfl)] at this
  have ht : ∀ j, ∃ k, (∀ a, d (.inl (j, .inl (.inr a))) = k) ∧ ∀ b, c (j, .inr (.inr b)) = k := by
    intro j
    refine h.free_colour hn1 (fun a => d (.inl (j, .inl a))) (fun b => c (j, .inr b)) (fun k => ?_)
      (fun k => ?_) (fun x => (hcd (.inr (.inl (j, x)))).symm)
    · have := hd (.inl (j, true)) k
      rwa [classA vR (.inl (j, true)) _ (iRA j) (vRA j) τR (fun _ => rfl)] at this
    · have := hc (j, false) k
      rwa [classB vL (j, false) _ (iLB j) (vLB j) τL (fun _ => rfl)] at this
  choose ks hs1 hs2 using hs
  choose kt ht1 ht2 using ht
  -- colours of the free slots on the left and on the right
  have cl : ∀ j x, c (j, free x) = Sum.elim (fun _ => ks j) (fun _ => kt j) x := by
    rintro j (x | x)
    · exact hs1 j x
    · exact ht2 j x
  have cr : ∀ j x, d (.inl (j, free x)) = Sum.elim (fun _ => kt j) (fun _ => ks j) x := by
    rintro j (x | x)
    · exact ht1 j x
    · exact hs2 j x
  have hst : ∀ j, ks j = kt j := by
    intro j
    have h1 : c (j, free α) = d (.inl (j, free α)) := hcd (.inr (.inr (.inl j)))
    rw [cl, cr] at h1
    rcases α with a | a <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
    · exact h1
    · exact h1.symm
  have hcl : ∀ j x, c (j, free x) = ks j := by
    intro j x; rw [cl]; cases x <;> simp [hst]
  have hcr : ∀ j x, d (.inl (j, free x)) = ks j := by
    intro j x; rw [cr]; cases x <;> simp [hst]
  have hstep : ∀ j : Fin m, ks j.castSucc = ks j.succ := by
    intro j
    have h1 : c (j.castSucc, free β) = d (.inl (j.succ, free β)) := hcd (.inr (.inr (.inr (.inl j))))
    rwa [hcl, hcr] at h1
  have hall : ∀ j, ks j = ks 0 := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih => rw [← hstep j, ih]
  -- all edges at the collecting vertex have the same colour
  have hzall : ∀ j, d (.inr j) = ks 0 := by
    intro j
    have h1 : c (j, free γ) = d (.inr j) := hcd (.inr (.inr (.inr (.inr j))))
    rw [← h1, hcl, hall]
  have h1 := hd (.inr ()) (ks 0)
  rw [hzc] at h1
  apply hm'
  convert h1 using 2
  rw [Finset.filter_true_of_mem fun j _ => hzall j, Finset.card_univ, Fintype.card_fin]

end chain

end Trailcore
