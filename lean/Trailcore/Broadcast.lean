import Trailcore.Transducer

/-!
# Networks of transducers

If a transducer has three different free slots, graphs can be built in which colours are copied any number
of times: `IsRigid.broadcast`. Each index `j` stands for a pair of transducers, one with its first vertex on
the left and one with its first vertex on the right, that have the same colour. One free slot is used to
join the two, one to join pairs, and one for output. The outputs of type `i` end at new vertices.

* `IsRigid.nae`: constraints "these `m + 1` variables do not all have the same colour" become typed graphs
  that satisfy the local condition, where `m` is the largest number of equal edges in a member of `D`.
* `IsRigid.not_konigN`: property `K_n` fails.
-/

namespace Trailcore

open Finset

variable {T : Type} [Finite T] [DecidableEq T] {D : Set (T → ℕ)} {n : ℕ} {P P₁ : T → ℕ}

omit [Finite T] in
/-- The edges that end at one vertex, all of type `i`, have an allowed class. -/
theorem cnt_const {A : Type} [Finite A] (i : T) (c : A → Fin n) (k : Fin n) :
    cnt (fun _ : A => i) (cls (fun _ => ()) c () k) = Pi.single i {a | c a = k}.ncard := by
  funext t
  rw [cnt_unit]
  by_cases h : t = i
  · subst h; simp
  · have : ∀ a : A, ¬ (i = t ∧ c a = k) := fun a h' => h h'.1.symm
    simp [h, this]

/-- **Networks of transducers.** The colours of the pairs `j : J` are arbitrary except that they agree
along the joins `src e`, `dst e`; the output of `j` is an edge of type `i` at the vertex `o j`. -/
theorem IsRigid.broadcast (h : IsRigid D n P P₁) (hD : IsLowerSet D) (hn : 1 ≤ n)
    {α β γ : FreeA P P₁ ⊕ FreeB P P₁} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    {J J₀ Z : Type} [Finite J] [Finite Z] (src dst : J₀ → J) (hsrc : Function.Injective src)
    (hdst : Function.Injective dst) (o : J → Z) {i : T}
    (hi : typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁) = i)
    (hZ : ∀ z, ∃ k : {j // o j = z} → Fin n, ∀ c, Pi.single i {j | k j = c}.ncard ∈ D) :
    ∃ G : TypedGraph T,
      Nat.card G.E ≤ Nat.card J * (2 * Nat.card (SlotA n P P₁ ⊕ SlotB n P P₁) + 1) ∧ G.Coverable D n ∧
      (G.Colourable D n ↔ ∃ k : J → Fin n, (∀ e, k (src e) = k (dst e)) ∧
        ∀ z c, Pi.single i {j : {j // o j = z} | k j = c}.ncard ∈ D) := by
  classical
  let AB := SlotA n P P₁ ⊕ SlotB n P P₁
  let SL := J × AB
  let SR := (J × AB) ⊕ J
  let side : AB → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let vL : SL → J × Bool := fun s => (s.1, side s.2)
  let vR : SR → (J × Bool) ⊕ Z := Sum.elim (fun s => .inl (s.1, side s.2)) (fun j => .inr (o j))
  let τL : SL → T := fun s => typeAB s.2
  let τR : SR → T := Sum.elim (fun s => typeAB s.2) (fun _ => i)
  let MM := (J × Bundle n P P₁) ⊕ (J × Bundle n P P₁) ⊕ J ⊕ J₀ ⊕ J
  let mL : MM → SL := Sum.elim (fun x => (x.1, .inl (.inl x.2))) (Sum.elim (fun x => (x.1, .inr (.inl x.2)))
    (Sum.elim (fun j => (j, free α)) (Sum.elim (fun e => (src e, free β)) (fun j => (j, free γ)))))
  let mR : MM → SR := Sum.elim (fun x => .inl (x.1, .inr (.inl x.2)))
    (Sum.elim (fun x => .inl (x.1, .inl (.inl x.2)))
    (Sum.elim (fun j => .inl (j, free α)) (Sum.elim (fun e => .inl (dst e, free β)) (fun j => .inr j))))
  have hfree : ∀ x y : FreeA P P₁ ⊕ FreeB P P₁, (free x : AB) = free y → x = y := fun x y h =>
    free_injective h
  have hbA : ∀ (x : Bundle n P P₁) y, (Sum.inl (Sum.inl x) : AB) ≠ free y := by
    rintro x (y | y) h <;> simp [free] at h
  have hbB : ∀ (x : Bundle n P P₁) y, (Sum.inr (Sum.inl x) : AB) ≠ free y := by
    rintro x (y | y) h <;> simp [free] at h
  have pl : ∀ {j k : J} {u v : AB}, ((j, u) : SL) = (k, v) → j = k ∧ u = v := fun h => Prod.ext_iff.1 h
  have hmL : Function.Injective mL := by
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | j | j) (⟨k, y⟩ | ⟨k, y⟩ | k | k | k) h
    · exact congrArg Sum.inl (Prod.ext (pl h).1 (Sum.inl_injective (Sum.inl_injective (pl h).2)))
    · cases (pl h).2
    · exact absurd (pl h).2 (hbA _ _)
    · exact absurd (pl h).2 (hbA _ _)
    · exact absurd (pl h).2 (hbA _ _)
    · cases (pl h).2
    · exact congrArg (fun x => Sum.inr (Sum.inl x))
        (Prod.ext (pl h).1 (Sum.inl_injective (Sum.inr_injective (pl h).2)))
    · exact absurd (pl h).2 (hbB _ _)
    · exact absurd (pl h).2 (hbB _ _)
    · exact absurd (pl h).2 (hbB _ _)
    · exact absurd (pl h).2.symm (hbA _ _)
    · exact absurd (pl h).2.symm (hbB _ _)
    · rw [(pl h).1]
    · exact absurd (hfree _ _ (pl h).2) hαβ
    · exact absurd (hfree _ _ (pl h).2) hαγ
    · exact absurd (pl h).2.symm (hbA _ _)
    · exact absurd (pl h).2.symm (hbB _ _)
    · exact absurd (hfree _ _ (pl h).2).symm hαβ
    · rw [hsrc (pl h).1]
    · exact absurd (hfree _ _ (pl h).2) hβγ
    · exact absurd (pl h).2.symm (hbA _ _)
    · exact absurd (pl h).2.symm (hbB _ _)
    · exact absurd (hfree _ _ (pl h).2).symm hαγ
    · exact absurd (hfree _ _ (pl h).2).symm hβγ
    · rw [(pl h).1]
  have pr : ∀ {j k : J} {u v : AB}, (.inl (j, u) : SR) = .inl (k, v) → j = k ∧ u = v :=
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
    · rw [hdst (pr h).1]
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rw [Sum.inr_injective h]
  have hm : ∀ x, τL (mL x) = τR (mR x) := by
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | j | j)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hi
  -- the stars of the vertices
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
  have vRZ : ∀ z s, vR s = .inr z ↔ ∃ a : {j // o j = z}, (.inr a.1 : SR) = s := by
    rintro z (s | k)
    · exact ⟨fun h => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
    · refine ⟨fun h => ⟨⟨k, Sum.inr_injective h⟩, rfl⟩, ?_⟩
      rintro ⟨a, h⟩; rw [← Sum.inr_injective h]; exact congrArg _ a.2
  have iLA : ∀ j, Function.Injective fun a : SlotA n P P₁ => ((j, .inl a) : SL) := fun j a b h =>
    Sum.inl_injective (Prod.ext_iff.1 h).2
  have iLB : ∀ j, Function.Injective fun a : SlotB n P P₁ => ((j, .inr a) : SL) := fun j a b h =>
    Sum.inr_injective (Prod.ext_iff.1 h).2
  have iRA : ∀ j, Function.Injective fun a : SlotA n P P₁ => (.inl (j, .inl a) : SR) := fun j a b h =>
    iLA j (Sum.inl_injective h)
  have iRB : ∀ j, Function.Injective fun a : SlotB n P P₁ => (.inl (j, .inr a) : SR) := fun j a b h =>
    iLB j (Sum.inl_injective h)
  have iRZ : ∀ z, Function.Injective fun a : {j // o j = z} => (.inr a.1 : SR) := fun z a b h =>
    Subtype.ext (Sum.inr_injective h)
  -- allowed colourings, vertex by vertex
  have allowedL : ∀ c : SL → Fin n, Allowed D vL τL c ↔ ∀ j k,
      cnt typeA (cls (fun _ => ()) (fun a : SlotA n P P₁ => c (j, .inl a)) () k) ∈ D ∧
      cnt typeB (cls (fun _ => ()) (fun a : SlotB n P P₁ => c (j, .inr a)) () k) ∈ D := by
    intro c
    constructor
    · intro hc j k
      have h1 := hc (j, true) k
      have h2 := hc (j, false) k
      rw [cnt_cls_star vL (j, true) _ (iLA j) (vLA j)] at h1
      rw [cnt_cls_star vL (j, false) _ (iLB j) (vLB j)] at h2
      exact ⟨h1, h2⟩
    · rintro hc ⟨j, _ | _⟩ k
      · rw [cnt_cls_star vL (j, false) _ (iLB j) (vLB j)]; exact (hc j k).2
      · rw [cnt_cls_star vL (j, true) _ (iLA j) (vLA j)]; exact (hc j k).1
  have allowedR : ∀ c : SR → Fin n, Allowed D vR τR c ↔ (∀ j k,
      cnt typeA (cls (fun _ => ()) (fun a : SlotA n P P₁ => c (.inl (j, .inl a))) () k) ∈ D ∧
      cnt typeB (cls (fun _ => ()) (fun a : SlotB n P P₁ => c (.inl (j, .inr a))) () k) ∈ D) ∧
      ∀ z k, Pi.single i {a : {j // o j = z} | c (.inr a.1) = k}.ncard ∈ D := by
    intro c
    constructor
    · intro hc
      refine ⟨fun j k => ?_, fun z k => ?_⟩
      · have h1 := hc (.inl (j, true)) k
        have h2 := hc (.inl (j, false)) k
        rw [cnt_cls_star vR (.inl (j, true)) _ (iRA j) (vRA j)] at h1
        rw [cnt_cls_star vR (.inl (j, false)) _ (iRB j) (vRB j)] at h2
        exact ⟨h1, h2⟩
      · have h1 := hc (.inr z) k
        rw [cnt_cls_star vR (.inr z) _ (iRZ z) (vRZ z)] at h1
        rw [← cnt_const]; exact h1
    · rintro ⟨h1, h2⟩ (⟨j, _ | _⟩ | z) k
      · rw [cnt_cls_star vR (.inl (j, false)) _ (iRB j) (vRB j)]; exact (h1 j k).2
      · rw [cnt_cls_star vR (.inl (j, true)) _ (iRA j) (vRA j)]; exact (h1 j k).1
      · rw [cnt_cls_star vR (.inr z) _ (iRZ z) (vRZ z)]
        have := h2 z k; rw [← cnt_const] at this; exact this
  -- a colouring for given colours of the pairs
  choose cA cB hAB hA hB hcA hcB using fun σ : Fin n => exists_transducer_colouring (P := P) (P₁ := P₁) hn σ
  let col : Fin n → AB → Fin n := fun σ => Sum.elim (cA σ) (cB σ)
  have hcAD : ∀ σ k, cnt typeA (cls (fun _ => ()) (cA σ) () k) ∈ D := by
    intro σ k; rw [hcA]; split_ifs; exacts [h.mem₁, h.mem]
  have hcBD : ∀ σ k, cnt typeB (cls (fun _ => ()) (cB σ) () k) ∈ D := by
    intro σ k; rw [hcB]; exact h.mem
  have hcolfree : ∀ σ x, col σ (free x) = σ := by
    rintro σ (x | x)
    · exact hA σ x
    · exact hB σ x
  let σ₀ : Fin n := ⟨0, hn⟩
  choose kZ hkZ using hZ
  let l : SL → Fin n := fun s => col σ₀ s.2
  let r : SR → Fin n := Sum.elim (fun s => col σ₀ s.2) (fun j => kZ (o j) ⟨j, rfl⟩)
  have hl : Allowed D vL τL l := (allowedL l).2 fun j k => ⟨hcAD σ₀ k, hcBD σ₀ k⟩
  have hr : Allowed D vR τR r := (allowedR r).2 ⟨fun j k => ⟨hcAD σ₀ k, hcBD σ₀ k⟩, fun z k => by
    have : {a : {j // o j = z} | r (.inr a.1) = k} = {a | kZ z a = k} := by
      ext ⟨j, rfl⟩; rfl
    rw [this]; exact hkZ z k⟩
  obtain ⟨G, hcard, hG, hiff⟩ := exists_slotGraph hD vL vR τL τR mL mR hmL hmR hm l r hl hr
  refine ⟨G, hcard.trans (le_of_eq ?_), hG, hiff.trans ⟨?_, ?_⟩⟩
  · have e1 : Nat.card SL = Nat.card J * Nat.card AB := Nat.card_prod _ _
    have e2 : Nat.card SR = Nat.card J * Nat.card AB + Nat.card J := by
      rw [← Nat.card_prod]; exact Nat.card_sum
    rw [e1, e2]; ring
  · -- colours of the pairs
    rintro ⟨c, d, hc, hd, hcd⟩
    have hc := (allowedL c).1 hc
    obtain ⟨hd, hdZ⟩ := (allowedR d).1 hd
    have hs : ∀ j, ∃ k, (∀ a, c (j, .inl (.inr a)) = k) ∧ ∀ b, d (.inl (j, .inr (.inr b))) = k := fun j =>
      h.free_colour hn (fun a => c (j, .inl a)) (fun b => d (.inl (j, .inr b))) (fun k => (hc j k).1)
        (fun k => (hd j k).2) fun x => hcd (.inl (j, x))
    have ht : ∀ j, ∃ k, (∀ a, d (.inl (j, .inl (.inr a))) = k) ∧ ∀ b, c (j, .inr (.inr b)) = k := fun j =>
      h.free_colour hn (fun a => d (.inl (j, .inl a))) (fun b => c (j, .inr b)) (fun k => (hd j k).1)
        (fun k => (hc j k).2) fun x => (hcd (.inr (.inl (j, x)))).symm
    choose ks hs1 hs2 using hs
    choose kt ht1 ht2 using ht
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
    refine ⟨ks, fun e => ?_, fun z k => ?_⟩
    · have h1 : c (src e, free β) = d (.inl (dst e, free β)) := hcd (.inr (.inr (.inr (.inl e))))
      rwa [hcl, hcr] at h1
    · have h1 : ∀ j, d (.inr j) = ks j := by
        intro j
        have h1 : c (j, free γ) = d (.inr j) := hcd (.inr (.inr (.inr (.inr j))))
        rw [← h1, hcl]
      have h2 := hdZ z k
      simp only [h1] at h2; exact h2
  · rintro ⟨k, hk, hkZ'⟩
    refine ⟨fun s => col (k s.1) s.2, Sum.elim (fun s => col (k s.1) s.2) k,
      (allowedL _).2 fun j c => ⟨hcAD (k j) c, hcBD (k j) c⟩,
      (allowedR _).2 ⟨fun j c => ⟨hcAD (k j) c, hcBD (k j) c⟩, hkZ'⟩, ?_⟩
    rintro (⟨j, x⟩ | ⟨j, x⟩ | j | e | j)
    · exact hAB (k j) x
    · exact (hAB (k j) x).symm
    · rfl
    · change col (k (src e)) (free β) = col (k (dst e)) (free β)
      rw [hcolfree, hcolfree, hk]
    · exact hcolfree _ _

/-- **Constraints.** Let `m` be the largest number with `m e_i ∈ D`, where `i` is the type of a free slot. For
variables `V` and constraints `C`, each with `m + 1` places that hold variables, there is a graph that
satisfies the local condition and is colourable if and only if the variables can be coloured so that no
constraint is constant. Its size is bounded by a constant times `|V| |C|`. -/
theorem IsRigid.nae (h : IsRigid D n P P₁) (hD : IsLowerSet D) (hn : 2 ≤ n)
    {α β γ : FreeA P P₁ ⊕ FreeB P P₁} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) {i : T}
    (hi : typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁) = i) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : Pi.single i m ∈ D) (hm' : Pi.single i (m + 1) ∉ D) :
    ∃ K : ℕ, ∀ (V C : Type) [Finite V] [Finite C] (sc : C → Fin (m + 1) → V), ∃ G : TypedGraph T,
      Nat.card G.E ≤ Nat.card V * Nat.card C * K ∧ G.Coverable D n ∧
        (G.Colourable D n ↔ ∃ f : V → Fin n, ∀ c, ∃ s s', f (sc c s) ≠ f (sc c s')) := by
  classical
  refine ⟨(m + 1) * (2 * Nat.card (SlotA n P P₁ ⊕ SlotB n P P₁) + 1), fun V C _ _ sc => ?_⟩
  have hD0 : ∀ x : ℕ, Pi.single i x ∈ D ↔ x ≤ m := by
    intro x
    constructor
    · intro hx; by_contra hc; push Not at hc
      exact hm' (hD (Pi.single_mono (f := fun _ => ℕ) i hc) hx)
    · intro hx; exact hD (Pi.single_mono (f := fun _ => ℕ) i hx) hm
  have := Fintype.ofFinite C
  let W := C × Fin (m + 1)
  let N := Fintype.card W
  let ε : Fin N ≃ W := (Fintype.equivFin W).symm
  let J := V × Fin N
  let J₀ := V × {j : ℕ // j + 1 < N}
  let src : J₀ → J := fun e => (e.1, ⟨e.2.1, by have := e.2.2; omega⟩)
  let dst : J₀ → J := fun e => (e.1, ⟨e.2.1 + 1, e.2.2⟩)
  have hsrc : Function.Injective src := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (Subtype.ext (congrArg Fin.val h2))
  have hdst : Function.Injective dst := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (Subtype.ext (Nat.succ_injective (congrArg Fin.val h2)))
  -- the output with index `(c, s)` of the variable at place `s` of `c` goes to `c`, all others to leaves
  let o : J → C ⊕ J := fun p => if sc (ε p.2).1 (ε p.2).2 = p.1 then .inl (ε p.2).1 else .inr p
  let place : ∀ c, Fin (m + 1) → {p // o p = .inl c} := fun c s =>
    ⟨(sc c s, ε.symm (c, s)), by simp [o]⟩
  have hplace : ∀ c, Function.Bijective (place c) := by
    intro c
    constructor
    · intro s s' h
      have h1 := congrArg (fun p => ε p.1.2) h
      simp only [place, Equiv.apply_symm_apply] at h1
      exact (Prod.ext_iff.1 h1).2
    · rintro ⟨⟨x, j⟩, hj⟩
      by_cases hs : sc (ε j).1 (ε j).2 = x
      · have h1 : o (x, j) = .inl (ε j).1 := by simp only [o, hs, ite_true]
        have h2 : (ε j).1 = c := Sum.inl_injective (h1.symm.trans hj)
        refine ⟨(ε j).2, Subtype.ext (Prod.ext ?_ ?_)⟩
        · change sc c (ε j).2 = x; rw [← h2]; exact hs
        · change ε.symm (c, (ε j).2) = j; rw [← h2, Prod.mk.eta, Equiv.symm_apply_apply]
      · have h1 : o (x, j) = .inr (x, j) := by simp only [o, hs, ite_false]
        cases h1.symm.trans hj
  have hcount : ∀ c (k : {p // o p = .inl c} → Fin n) (a : Fin n),
      {p | k p = a}.ncard = {s | k (place c s) = a}.ncard := by
    intro c k a
    rw [← Set.ncard_image_of_injective {s | k (place c s) = a} (hplace c).1]
    congr 1; ext p
    constructor
    · intro hp; obtain ⟨s, rfl⟩ := (hplace c).2 p; exact ⟨s, hp, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  have hcard : ∀ (g : Fin (m + 1) → Fin n) (a : Fin n), {s | g s = a}.ncard ≤ m ↔ ¬ ∀ s, g s = a := by
    intro g a
    have huniv : (Set.univ : Set (Fin (m + 1))).ncard = m + 1 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    constructor
    · intro h1 h2
      have : {s | g s = a} = Set.univ := Set.eq_univ_of_forall h2
      rw [this, huniv] at h1; omega
    · intro h1
      have h2 : {s | g s = a} ⊂ Set.univ := Set.ssubset_univ_iff.2 fun h3 => h1 fun s => by
        have : s ∈ {s | g s = a} := h3 ▸ Set.mem_univ s
        exact this
      have := Set.ncard_lt_ncard h2 Set.finite_univ; omega
  have hleaf : ∀ p (k : {q // o q = .inr p} → Fin n) (a : Fin n), {q | k q = a}.ncard ≤ m := by
    intro p k a
    have h1 : ∀ q : {q // o q = .inr p}, q.1 = p := by
      rintro ⟨q, hq⟩
      by_cases hs : sc (ε q.2).1 (ε q.2).2 = q.1
      · simp only [o, hs, ite_true] at hq; cases hq
      · simp only [o, hs, ite_false] at hq; exact Sum.inr_injective hq
    refine le_trans ?_ hm1
    exact (Set.ncard_le_one_iff (Set.toFinite _)).2 fun {x y} _ _ => Subtype.ext ((h1 x).trans (h1 y).symm)
  obtain ⟨G, h1, h2, h3⟩ := h.broadcast hD (by omega) hαβ hαγ hβγ src dst hsrc hdst o hi (by
    rintro (c | p)
    · -- the first place gets colour one, the others colour zero
      let e := Equiv.ofBijective _ (hplace c)
      refine ⟨fun p => if e.symm p = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩, fun a => ?_⟩
      rw [hD0, hcount, hcard]
      intro h4
      have h5 := h4 0
      have h6 := h4 ⟨1, by omega⟩
      have e1 : ∀ s, e.symm (place c s) = s := fun s => e.symm_apply_apply s
      simp only [e1] at h5 h6
      have h7 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by
        have := congrArg Fin.val h; simp at this
      simp only [h7, ite_true, ite_false] at h5 h6
      have := h5.trans h6.symm
      exact absurd (congrArg Fin.val this) (by simp)
    · exact ⟨fun _ => ⟨0, by omega⟩, fun a => (hD0 _).2 (hleaf _ _ _)⟩)
  refine ⟨G, h1.trans (le_of_eq ?_), h2, h3.trans ⟨?_, ?_⟩⟩
  · have e1 : Nat.card J = Nat.card V * (Nat.card C * (m + 1)) := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin]
      simp only [N, W]
      rw [Fintype.card_prod, Fintype.card_fin, Nat.card_eq_fintype_card (α := C)]
    rw [e1]; ring
  · rintro ⟨k, hk, hkZ⟩
    -- the colour of a variable
    have hconst : ∀ x (j : Fin N), k (x, j) = k (x, ⟨0, by have := j.2; omega⟩) := by
      rintro x ⟨j, hj⟩
      induction j with
      | zero => rfl
      | succ j ih => rw [← ih (by omega)]; exact (hk (x, ⟨j, hj⟩)).symm
    refine ⟨fun x => if hN : 0 < N then k (x, ⟨0, hN⟩) else ⟨0, by omega⟩, fun c => ?_⟩
    have hN : 0 < N := Fintype.card_pos_iff.2 ⟨(c, 0)⟩
    simp only [hN, dite_true]
    by_contra hc
    push Not at hc
    have h4 := (hD0 _).1 (hkZ (.inl c) (k (sc c 0, ⟨0, hN⟩)))
    rw [hcount, hcard] at h4
    refine h4 fun s => ?_
    change k (sc c s, ε.symm (c, s)) = _
    rw [hconst]; exact hc s 0
  · rintro ⟨f, hf⟩
    refine ⟨fun p => f p.1, fun e => rfl, ?_⟩
    rintro (c | p) a
    · rw [hD0, hcount c (fun p => f p.1.1), hcard]
      intro h4
      obtain ⟨s, s', h5⟩ := hf c
      exact h5 ((h4 s).trans (h4 s').symm)
    · exact (hD0 _).2 (hleaf _ (fun q => f q.1.1) _)

omit [Finite T] in
/-- A finite set contains only finitely many multiples of a unit vector. -/
theorem exists_max_multiple (hfin : D.Finite) (i : T) (hi : Pi.single i 1 ∈ D) :
    ∃ m, 1 ≤ m ∧ Pi.single i m ∈ D ∧ Pi.single i (m + 1) ∉ D := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ m, (Pi.single i (m + 1) : T → ℕ) ∈ D := fun m => by
    induction m with
    | zero => exact hi
    | succ m ih => exact hcon _ (by omega) ih
  exact Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (Pi.single i (m + 1) : T → ℕ))
    (fun a b h => Nat.succ_injective (Pi.single_injective i h)) hall hfin

/-- If a transducer has three different free slots, property `K_n` fails. -/
theorem IsRigid.not_konigN (h : IsRigid D n P P₁) (hD : IsLowerSet D) (hfin : D.Finite)
    (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n) (α β γ : FreeA P P₁ ⊕ FreeB P P₁) (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) : ¬ KonigN D n := by
  intro hK
  obtain ⟨m, hm1, hm, hm'⟩ := exists_max_multiple hfin (typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁)) (hunit _)
  obtain ⟨K, hK'⟩ := h.nae hD hn hαβ hαγ hβγ rfl hm1 hm hm'
  -- one variable and one constraint
  obtain ⟨G, _, hG, hiff⟩ := hK' Unit Unit fun _ _ => ()
  obtain ⟨f, hf⟩ := hiff.1 (hK G hG)
  obtain ⟨_, _, h1⟩ := hf ()
  exact h1 rfl

end Trailcore
