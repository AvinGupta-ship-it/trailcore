import Trailcore.Typed

/-!
# Building typed graphs from stars

A graph is described by the slots (half-edges) at its inner vertices and a partial matching between
left and right slots of equal type. Unmatched slots become edges to private leaves.
-/

namespace Trailcore

theorem cnt_le_of_injOn {E E' T : Type*} {τ : E → T} {τ' : E' → T} {A : Finset E} {B : Finset E'}
    (g : E → E') (hg : ∀ e ∈ A, g e ∈ B) (hinj : Set.InjOn g A) (hτ : ∀ e ∈ A, τ' (g e) = τ e) :
    cnt τ A ≤ cnt τ' B := by
  classical
  intro t
  refine Finset.card_le_card_of_injOn g ?_ (hinj.mono (by
    intro x hx; exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1))
  intro e he
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 he)
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hg e h1, by rw [hτ e h1, h2]⟩)

theorem cnt_congr {E T : Type*} {τ τ' : E → T} {A : Finset E} (h : ∀ e ∈ A, τ e = τ' e) :
    cnt τ A = cnt τ' A := by
  classical
  funext t
  exact congrArg Finset.card (Finset.filter_congr fun e he => by rw [h e he])

theorem cnt_le_of_slot {E E' T : Type*} {τ : E → T} {τ' : E' → T} {A : Finset E} {B : Finset E'}
    (slot : E → Option E') (h : ∀ e ∈ A, ∃ s ∈ B, slot e = some s ∧ τ' s = τ e)
    (hinj : ∀ e e' s, slot e = some s → slot e' = some s → e = e') : cnt τ A ≤ cnt τ' B := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · intro t; simp [cnt]
  obtain ⟨s₀, _⟩ := h a ha
  have : ∀ e, ∃ s, e ∈ A → s ∈ B ∧ slot e = some s ∧ τ' s = τ e := fun e => by
    by_cases he : e ∈ A
    · obtain ⟨s, h1, h2⟩ := h e he; exact ⟨s, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨s₀, fun h => absurd h he⟩
  choose g hg using this
  refine cnt_le_of_injOn g (fun e he => (hg e he).1) ?_ (fun e he => (hg e he).2.2)
  intro e he e' he' hee
  exact hinj e e' (g e) (hg e he).2.1 (hee ▸ (hg e' he').2.1)

/-- **Graphs from slots.** For local colourings `l`, `r` of the slots on both sides and a partial matching
of slots with equal types there is a graph that is coverable and that is colourable if and only if the
slots have local colourings that agree on matched slots. It has at most one edge for every slot. -/
theorem exists_slotGraph {T : Type} {D : Set (T → ℕ)} (hD : IsLowerSet D) {n : ℕ}
    {SL SR VL VR M : Type} [Finite SL] [Finite SR] [Finite VL] [Finite VR]
    (vL : SL → VL) (vR : SR → VR) (τL : SL → T) (τR : SR → T)
    (mL : M → SL) (mR : M → SR) (hmL : Function.Injective mL) (hmR : Function.Injective mR)
    (hm : ∀ m, τL (mL m) = τR (mR m))
    (l : SL → Fin n) (r : SR → Fin n) (hl : Allowed D vL τL l) (hr : Allowed D vR τR r) :
    ∃ G : TypedGraph T, Nat.card G.E ≤ Nat.card SL + Nat.card SR ∧ G.Coverable D n ∧
      (G.Colourable D n ↔ ∃ (c : SL → Fin n) (d : SR → Fin n), Allowed D vL τL c ∧ Allowed D vR τR d ∧
        ∀ m, c (mL m) = d (mR m)) := by
  classical
  -- the edges: all left slots, and the unmatched right slots
  let E := SL ⊕ {s : SR // ∀ m, mR m ≠ s}
  let left : E → VL ⊕ SR := Sum.elim (fun s => .inl (vL s)) (fun s => .inr s)
  let right : E → VR ⊕ SL := Sum.elim
    (fun s => if h : ∃ m, mL m = s then .inl (vR (mR h.choose)) else .inr s) (fun s => .inl (vR s))
  let type : E → T := Sum.elim τL (fun s => τR s)
  have hright : ∀ m, right (.inl (mL m)) = .inl (vR (mR m)) := by
    intro m
    have h : ∃ m', mL m' = mL m := ⟨m, rfl⟩
    simp only [right, Sum.elim_inl, h, dite_true]
    rw [hmL h.choose_spec]
  have hright' : ∀ s, (¬ ∃ m, mL m = s) → right (.inl s) = .inr s := by
    intro s h; simp only [right, Sum.elim_inl, h, dite_false]
  -- the right slot of an edge
  let slotR : E → Option SR := Sum.elim
    (fun s => if h : ∃ m, mL m = s then some (mR h.choose) else none) (fun s => some s)
  have hslot : ∀ m, slotR (.inl (mL m)) = some (mR m) := by
    intro m
    have h : ∃ m', mL m' = mL m := ⟨m, rfl⟩
    simp only [slotR, Sum.elim_inl, h, dite_true]
    rw [hmL h.choose_spec]
  have hcase : ∀ e v, right e = .inl v → ∃ s, slotR e = some s ∧ vR s = v ∧ τR s = type e := by
    rintro (s | s) v hv
    · by_cases h : ∃ m, mL m = s
      · obtain ⟨m, rfl⟩ := h
        rw [hright] at hv
        exact ⟨mR m, hslot m, Sum.inl_injective hv, (hm m).symm⟩
      · rw [hright' s h] at hv; cases hv
    · exact ⟨s, rfl, Sum.inl_injective hv, rfl⟩
  have hslotinj : ∀ e e' s, slotR e = some s → slotR e' = some s → e = e' := by
    rintro (s | s) (s' | s') t h1 h2
    · by_cases h : ∃ m, mL m = s <;> by_cases h' : ∃ m, mL m = s'
      · obtain ⟨m, rfl⟩ := h
        obtain ⟨m', rfl⟩ := h'
        rw [hslot] at h1 h2
        rw [hmR (Option.some.inj (h1.trans h2.symm))]
      · simp [slotR, h'] at h2
      · simp [slotR, h] at h1
      · simp [slotR, h] at h1
    · by_cases h : ∃ m, mL m = s
      · obtain ⟨m, rfl⟩ := h
        rw [hslot] at h1
        exact absurd (Option.some.inj (h1.trans h2.symm)) (s'.2 m)
      · simp [slotR, h] at h1
    · by_cases h : ∃ m, mL m = s'
      · obtain ⟨m, rfl⟩ := h
        rw [hslot] at h2
        exact absurd (Option.some.inj (h2.trans h1.symm)) (s.2 m)
      · simp [slotR, h] at h2
    · have : (s : SR) = s' := Option.some.inj (h1.trans h2.symm)
      rw [Subtype.ext this]
  let G : TypedGraph T := ⟨E, VL ⊕ SR, VR ⊕ SL, left, right, type⟩
  -- a single edge is allowed, since it is contained in an allowed class
  have hone : ∀ (e : E) (A : Finset E), A ⊆ {e} → cnt type A ∈ D := by
    intro e A hA
    rcases e with s | s
    · refine hD (cnt_le_of_injOn (fun _ => s) (fun e he => ?_) ?_ ?_) (hl (vL s) (l s))
      · exact mem_cls.2 ⟨rfl, rfl⟩
      · intro x hx y hy _
        rw [Finset.mem_singleton.1 (hA (Finset.mem_coe.1 hx)),
          Finset.mem_singleton.1 (hA (Finset.mem_coe.1 hy))]
      · intro x hx; rw [Finset.mem_singleton.1 (hA hx)]; rfl
    · refine hD (cnt_le_of_injOn (fun _ => s.1) (fun e he => ?_) ?_ ?_) (hr (vR s) (r s))
      · exact mem_cls.2 ⟨rfl, rfl⟩
      · intro x hx y hy _
        rw [Finset.mem_singleton.1 (hA (Finset.mem_coe.1 hx)),
          Finset.mem_singleton.1 (hA (Finset.mem_coe.1 hy))]
      · intro x hx; rw [Finset.mem_singleton.1 (hA hx)]; rfl
  let slotL : E → Option SL := Sum.elim some (fun _ => none)
  have hslotL : ∀ e e' s, slotL e = some s → slotL e' = some s → e = e' := by
    rintro (s | s) (s' | s') t h1 h2
    · rw [Option.some.inj (h1.trans h2.symm)]
    · cases h2
    · cases h1
    · cases h1
  have hG : G.Coverable D n := by
    constructor
    · rintro (v | s)
      · refine ⟨Sum.elim l (fun s => r s), fun i => hD (cnt_le_of_slot slotL ?_ hslotL) (hl v i)⟩
        rintro (e | e) he
        · obtain ⟨h1, h2⟩ := mem_cls.1 he
          exact ⟨e, mem_cls.2 ⟨Sum.inl_injective h1, h2⟩, rfl, rfl⟩
        · cases (mem_cls.1 he).1
      · refine ⟨Sum.elim l (fun s => r s), fun i => ?_⟩
        by_cases hs : ∀ m, mR m ≠ s
        · refine hone (.inr ⟨s, hs⟩) _ ?_
          rintro (e | e) he
          · cases (mem_cls.1 he).1
          · have : (e : SR) = s := Sum.inr_injective (mem_cls.1 he).1
            simp [← this]
        · have : cls G.left (Sum.elim l (fun s => r s)) (Sum.inr s) i = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            rcases e with e | e
            · intro he; cases (mem_cls.1 he).1
            · intro he
              have : (e : SR) = s := Sum.inr_injective (mem_cls.1 he).1
              exact hs (this ▸ e.2)
          rw [this]
          push Not at hs
          obtain ⟨m, _⟩ := hs
          exact hone (.inl (mL m)) ∅ (Finset.empty_subset _)
    · rintro (v | s)
      · refine ⟨fun e => match slotR e with | some s => r s | none => (Sum.elim l (fun s => r s) e),
          fun i => hD (cnt_le_of_slot slotR ?_ hslotinj) (hr v i)⟩
        intro e he
        obtain ⟨h1, h2⟩ := mem_cls.1 he
        obtain ⟨s, h3, h4, h5⟩ := hcase e v h1
        rw [h3] at h2
        exact ⟨s, mem_cls.2 ⟨h4, h2⟩, h3, h5⟩
      · refine ⟨Sum.elim l (fun s => r s), fun i => hone (.inl s) _ ?_⟩
        rintro (e | e) he
        · obtain ⟨h1, _⟩ := mem_cls.1 he
          by_cases h : ∃ m, mL m = e
          · obtain ⟨m, rfl⟩ := h
            have := (hright m).symm.trans h1
            cases this
          · have := (hright' e h).symm.trans h1
            rw [Sum.inr_injective this]; simp
        · cases (mem_cls.1 he).1
  refine ⟨G, ?_, hG, ?_, ?_⟩
  · have h1 : Nat.card E = Nat.card SL + Nat.card {s : SR // ∀ m, mR m ≠ s} := Nat.card_sum
    have h2 : Nat.card {s : SR // ∀ m, mR m ≠ s} ≤ Nat.card SR := Finite.card_subtype_le _
    change Nat.card E ≤ _
    omega
  swap
  · -- colourings of the slots give a colouring of the graph
    rintro ⟨c, d, hc, hd, hcd⟩
    have hsR : ∀ e s, slotR e = some s → Sum.elim c (fun s => d s.1) e = d s := by
      rintro (e | e) s hs
      · by_cases h : ∃ m, mL m = e
        · obtain ⟨m, rfl⟩ := h
          obtain rfl := Option.some.inj ((hslot m).symm.trans hs)
          exact hcd m
        · simp [slotR, h] at hs
      · obtain rfl : (e : SR) = s := Option.some.inj hs
        rfl
    refine ⟨Sum.elim c (fun s => d s.1), ?_, ?_⟩
    · rintro (v | s) i
      · refine hD (cnt_le_of_slot slotL ?_ hslotL) (hc v i)
        rintro (e | e) he
        · obtain ⟨h1, h2⟩ := mem_cls.1 he
          exact ⟨e, mem_cls.2 ⟨Sum.inl_injective h1, h2⟩, rfl, rfl⟩
        · cases (mem_cls.1 he).1
      · by_cases hs : ∀ m, mR m ≠ s
        · refine hone (.inr ⟨s, hs⟩) _ ?_
          rintro (e | e) he
          · cases (mem_cls.1 he).1
          · have : (e : SR) = s := Sum.inr_injective (mem_cls.1 he).1
            simp [← this]
        · have : cls G.left (Sum.elim c (fun s => d s.1)) (Sum.inr s) i = ∅ := by
            ext e
            simp only [Finset.notMem_empty, iff_false]
            rcases e with e | e
            · intro he; cases (mem_cls.1 he).1
            · intro he
              have : (e : SR) = s := Sum.inr_injective (mem_cls.1 he).1
              exact hs (this ▸ e.2)
          rw [this]
          push Not at hs
          obtain ⟨m, _⟩ := hs
          exact hone (.inl (mL m)) ∅ (Finset.empty_subset _)
    · rintro (v | s) i
      · refine hD (cnt_le_of_slot slotR ?_ hslotinj) (hd v i)
        intro e he
        obtain ⟨h1, h2⟩ := mem_cls.1 he
        obtain ⟨s, h3, h4, h5⟩ := hcase e v h1
        rw [hsR e s h3] at h2
        exact ⟨s, mem_cls.2 ⟨h4, h2⟩, h3, h5⟩
      · refine hone (.inl s) _ ?_
        rintro (e | e) he
        · obtain ⟨h1, _⟩ := mem_cls.1 he
          by_cases h : ∃ m, mL m = e
          · obtain ⟨m, rfl⟩ := h
            have := (hright m).symm.trans h1
            cases this
          · have := (hright' e h).symm.trans h1
            rw [Sum.inr_injective this]; simp
        · cases (mem_cls.1 he).1
  rintro ⟨c, h1, h2⟩
  -- every right slot belongs to an edge
  have hex : ∀ s, ∃ e, slotR e = some s := by
    intro s
    by_cases h : ∃ m, mR m = s
    · obtain ⟨m, rfl⟩ := h; exact ⟨_, hslot m⟩
    · push Not at h; exact ⟨.inr ⟨s, h⟩, rfl⟩
  choose eR heR using hex
  have hback : ∀ e s, slotR e = some s → right e = .inl (vR s) ∧ type e = τR s := by
    rintro (e | e) s hs
    · by_cases h : ∃ m, mL m = e
      · obtain ⟨m, rfl⟩ := h
        obtain rfl := Option.some.inj ((hslot m).symm.trans hs)
        exact ⟨hright m, hm m⟩
      · simp [slotR, h] at hs
    · obtain rfl : (e : SR) = s := Option.some.inj hs
      exact ⟨rfl, rfl⟩
  refine ⟨fun s => c (.inl s), fun s => c (eR s), fun v i => ?_, fun v i => ?_, fun m => ?_⟩
  · refine hD (cnt_le_of_injOn (fun s => (.inl s : E)) (fun s hs => ?_) ?_ (fun _ _ => rfl))
      (h1 (.inl v) i)
    · obtain ⟨h3, h4⟩ := mem_cls.1 hs
      exact mem_cls.2 ⟨congrArg _ h3, h4⟩
    · exact Sum.inl_injective.injOn
  · refine hD (cnt_le_of_injOn eR (fun s hs => ?_) ?_ (fun s _ => (hback _ _ (heR s)).2))
      (h2 (.inl v) i)
    · obtain ⟨h3, h4⟩ := mem_cls.1 hs
      exact mem_cls.2 ⟨by rw [← h3]; exact (hback _ _ (heR s)).1, h4⟩
    · intro s _ s' _ hss
      have := (heR s).symm.trans ((congrArg slotR hss).trans (heR s'))
      exact Option.some.inj this
  · show c (.inl (mL m)) = c (eR (mR m))
    rw [hslotinj _ _ _ (heR (mR m)) (hslot m)]

/-- If `D` has property `K_n`, local colourings of the slots can be replaced by colourings that agree on
matched slots. -/
theorem KonigN.slots {T : Type} {D : Set (T → ℕ)} (hD : IsLowerSet D) {n : ℕ} (h : KonigN D n)
    {SL SR VL VR M : Type} [Finite SL] [Finite SR] [Finite VL] [Finite VR]
    (vL : SL → VL) (vR : SR → VR) (τL : SL → T) (τR : SR → T)
    (mL : M → SL) (mR : M → SR) (hmL : Function.Injective mL) (hmR : Function.Injective mR)
    (hm : ∀ m, τL (mL m) = τR (mR m))
    (l : SL → Fin n) (r : SR → Fin n) (hl : Allowed D vL τL l) (hr : Allowed D vR τR r) :
    ∃ (c : SL → Fin n) (d : SR → Fin n), Allowed D vL τL c ∧ Allowed D vR τR d ∧
      ∀ m, c (mL m) = d (mR m) :=
  have ⟨G, _, hG, hiff⟩ := exists_slotGraph hD vL vR τL τR mL mR hmL hmR hm l r hl hr
  hiff.1 (h G hG)

end Trailcore
