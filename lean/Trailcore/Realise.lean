import Trailcore.Systems

/-!
# Typed graphs and systems

* `exists_unsolvable`: a graph that violates property `K_2` gives a system without solution (Lemma 3.2).
* `realise`: for a connected matroid every system is equivalent to a typed graph whose stars are covered by two
  independent sets (Lemma 3.3).
-/

namespace Trailcore

open Finset

variable {T : Type} [DecidableEq T] {M : Matroid T}

/-- The slots used by the edges on one side of a graph with an allowed local colouring. -/
theorem exists_slots [Finite T] {E V : Type} [Finite E] {f : E → V} {τ : E → T} {l : E → Fin 2}
    (hl : Allowed (indepSys M) f τ l) : ∃ (β : V → Pair M) (a : E → Port β), Function.Injective a ∧
      (∀ e, (a e).1 = f e) ∧ ∀ e, portType β (a e) = τ e := by
  classical
  have hB : ∀ (v : V) (i : Fin 2), ∃ B : Finset T, M.IsBase (B : Set T) ∧ ∀ e ∈ cls f l v i, τ e ∈ B := by
    intro v i
    obtain ⟨B, hB, hsub⟩ := (cnt_mem_indepSys.1 (hl v i)).2.exists_isBase_superset
    exact ⟨(Set.toFinite B).toFinset, by simpa using hB, fun e he => by simpa using hsub ⟨e, he, rfl⟩⟩
  choose B hB hBl using hB
  have hBe : ∀ e, τ e ∈ B (f e) (l e) := fun e => hBl _ _ e (mem_cls.2 ⟨rfl, rfl⟩)
  have hinj : ∀ e e', f e = f e' → l e = l e' → τ e = τ e' → e = e' := by
    intro e e' h1 h2 h3
    exact (cnt_mem_indepSys.1 (hl (f e) (l e))).1 (mem_cls.2 ⟨rfl, rfl⟩) (mem_cls.2 ⟨h1.symm, h2.symm⟩) h3
  let β : V → Pair M := fun v => ⟨(B v 0, B v 1), hB v 0, hB v 1⟩
  have hD : ∀ e, τ e ∉ B (f e) 0 ∩ B (f e) 1 → τ e ∈ symmDiff (B (f e) 0) (B (f e) 1) := by
    intro e h
    have := hBe e
    simp only [mem_inter, mem_symmDiff] at h ⊢
    rcases Fin.exists_fin_two.1 ⟨l e, rfl⟩ with h0 | h0 <;> rw [h0] at this <;> tauto
  let a : E → Port β := fun e => ⟨f e, if h : τ e ∈ B (f e) 0 ∩ B (f e) 1 then .inr (⟨τ e, h⟩, l e == 1)
    else .inl ⟨τ e, hD e h⟩⟩
  have hτ : ∀ e, portType β (a e) = τ e := by
    intro e
    change slotType (a e).2 = τ e
    by_cases h : τ e ∈ B (f e) 0 ∩ B (f e) 1
    · simp only [a, h, dite_true]; rfl
    · simp only [a, h, dite_false]; rfl
  refine ⟨β, a, fun e e' h => ?_, fun e => rfl, hτ⟩
  have h1 : f e = f e' := congrArg Sigma.fst h
  have h2 : τ e = τ e' := by rw [← hτ, ← hτ, h]
  by_contra hne
  have h3 : l e ≠ l e' := fun h3 => hne (hinj e e' h1 h3 h2)
  have h4 := hBe e
  have h5 := hBe e'
  rw [← h1, ← h2] at h5
  have h6 : τ e ∈ B (f e) 0 ∩ B (f e) 1 := by
    rw [mem_inter]
    generalize l e = x at *
    generalize l e' = y at *
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl h3 | exact ⟨h4, h5⟩ | exact ⟨h5, h4⟩
  have h7 : ∀ (v : V) (t : T) (k : Bool) (ht : t ∈ B v 0 ∩ B v 1), f e' = v → τ e' = t →
      a e' = ⟨v, .inr (⟨t, ht⟩, k)⟩ → (l e' == 1) = k := by
    rintro v t k ht rfl rfl h8
    simp only [a, ht, dite_true] at h8
    have := eq_of_heq (Sigma.mk.inj h8).2
    exact congrArg Prod.snd (Sum.inr_injective this)
  have h8 := h7 (f e) (τ e) (l e == 1) h6 h1.symm h2.symm (by rw [← h]; simp only [a, h6, dite_true])
  apply h3
  generalize l e = x at h8 ⊢
  generalize l e' = y at h8 ⊢
  revert x y; decide

/-- **Lemma 3.2.** A graph that violates property `K_2` gives a system without solution. -/
theorem exists_unsolvable [Finite T] (h : ¬ KonigN (indepSys M) 2) :
    ∃ (W ι : Type) (_ : Finite W) (_ : Finite ι) (β : W → Pair M) (p q : ι → Port β),
      Function.Injective (Sum.elim p q) ∧ ¬ ∃ c, Solves β p q c := by
  unfold KonigN at h
  push Not at h
  obtain ⟨G, hG, hc⟩ := h
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  obtain ⟨β, a, ha, ha1, ha2⟩ := exists_slots hl
  obtain ⟨γ, b, hb, hb1, hb2⟩ := exists_slots hr
  let δ : G.L ⊕ G.R → Pair M := Sum.elim β γ
  let p : G.E → Port δ := fun e => ⟨.inl (a e).1, (a e).2⟩
  let q : G.E → Port δ := fun e => ⟨.inr (b e).1, (b e).2⟩
  have hp : Function.Injective p := by
    intro e e' h
    refine ha ?_
    have h1 : (a e).1 = (a e').1 := Sum.inl_injective (congrArg Sigma.fst h)
    have h2 := (Sigma.mk.inj h).2
    exact Sigma.ext h1 h2
  have hq : Function.Injective q := by
    intro e e' h
    refine hb ?_
    have h1 : (b e).1 = (b e').1 := Sum.inr_injective (congrArg Sigma.fst h)
    have h2 := (Sigma.mk.inj h).2
    exact Sigma.ext h1 h2
  refine ⟨G.L ⊕ G.R, G.E, inferInstance, inferInstance, δ, p, q, ?_, ?_⟩
  · rintro (e | e) (e' | e') h
    · exact congrArg _ (hp h)
    · cases congrArg Sigma.fst h
    · cases congrArg Sigma.fst h
    · exact congrArg _ (hq h)
  · rintro ⟨c, hc1, hc2⟩
    refine hc ⟨fun e => c (p e), fun v i => ?_, fun v i => ?_⟩
    · refine indepSys_isLowerSet M (cnt_le_of_injOn p (fun e he => ?_) hp.injOn fun e _ => ?_) (hc1 (.inl v) i)
      · obtain ⟨h1, h2⟩ := mem_cls.1 he
        exact mem_cls.2 ⟨congrArg _ ((ha1 e).trans h1), h2⟩
      · exact ha2 e
    · refine indepSys_isLowerSet M (cnt_le_of_injOn q (fun e he => ?_) hq.injOn fun e _ => ?_) (hc1 (.inr v) (flip2 i))
      · obtain ⟨h1, h2⟩ := mem_cls.1 he
        refine mem_cls.2 ⟨congrArg _ ((hb1 e).trans h1), ?_⟩
        have := hc2 e
        rw [h2] at this
        exact ((eq_flip2 _ _).1 this.symm)
      · exact hb2 e

/-- A star that forces two slots of given types to have different colours: the two types and two copies of every
element of `K`. -/
theorem exists_connector [Finite T] (hconn : Connected M) {s t : T} (hs : M.IsNonloop s) (ht : M.IsNonloop t) :
    ∃ K : Finset T, s ∉ K ∧ t ∉ K ∧ M.Indep (insert s K : Finset T) ∧ M.Indep (insert t K : Finset T) ∧
      (s = t ∨ ¬ M.Indep (insert s (insert t K) : Finset T)) := by
  classical
  by_cases hst : s = t
  · subst hst
    refine ⟨∅, by simp, by simp, ?_, ?_, .inl rfl⟩ <;> simpa using hs
  · obtain ⟨C, hC, hsC, htC⟩ := hconn s hs.mem_ground t ht.mem_ground hst
    have hfin : C.Finite := Set.toFinite C
    have h1 : ((insert s (hfin.toFinset \ {s, t}) : Finset T) : Set T) = C \ {t} := by
      ext x; simp only [coe_insert, coe_sdiff, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_sdiff,
        coe_singleton, Set.mem_singleton_iff]
      by_cases e : x = s
      · subst e; simp [hsC, hst]
      · simp [e]
    have h2 : ((insert t (hfin.toFinset \ {s, t}) : Finset T) : Set T) = C \ {s} := by
      ext x; simp only [coe_insert, coe_sdiff, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_sdiff,
        coe_singleton, Set.mem_singleton_iff]
      by_cases e : x = t
      · subst e; simp [htC, Ne.symm hst]
      · simp [e]
    refine ⟨hfin.toFinset \ {s, t}, by simp, by simp, ?_, ?_, .inr ?_⟩
    · rw [h1]; exact hC.sdiff_singleton_indep htC
    · rw [h2]; exact hC.sdiff_singleton_indep hsC
    · intro h
      refine hC.dep.not_indep (h.subset fun x hx => ?_)
      simp only [coe_insert, coe_sdiff, Set.Finite.coe_toFinset, Set.mem_insert_iff, Set.mem_sdiff,
        coe_singleton, Set.mem_singleton_iff]
      tauto

theorem isNonloop_portType {W : Type} {β : W → Pair M} (s : Port β) : M.IsNonloop (portType β s) := by
  obtain ⟨w, s⟩ := s
  change M.IsNonloop (slotType s)
  have hB := (β w).2
  rcases s with ⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩
  · rcases mem_symmDiff.1 hx with h | h
    · exact hB.1.indep.isNonloop_of_mem (mem_coe.2 h.1)
    · exact hB.2.indep.isNonloop_of_mem (mem_coe.2 h.1)
  · exact hB.1.indep.isNonloop_of_mem (mem_coe.2 (mem_inter.1 hx).1)

theorem cond_flip2_inj : ∀ (b b' : Bool) (x : Fin 2), cond b (flip2 x) x = cond b' (flip2 x) x → b = b' := by decide

/-- The difference of two bases is a valid split of their pair. -/
theorem sdiff_mem_splits {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) :
    B \ B' ∈ splits M B B' := by
  refine ⟨fun t ht => mem_symmDiff.2 (.inl (mem_sdiff.1 ht)), ?_, ?_⟩
  · convert hB using 2
    ext t; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · convert hB' using 2
    ext t; simp only [mem_union, mem_inter, mem_sdiff, mem_symmDiff]; tauto

/-- The slots of a family of connectors. -/
abbrev ConnSlot {ι : Type} (K : ι → Finset T) : Type := Σ i, ({x // x ∈ K i} × Bool) ⊕ Bool

/-- The types of the slots of connectors. -/
def connType {ι : Type} {K : ι → Finset T} (s t : ι → T) (z : ConnSlot K) : T :=
  Sum.elim (fun x => (x.1 : T)) (fun b => cond b (t z.1) (s z.1)) z.2

/-- The colouring of connectors in which the first slots have given colours. -/
def connColour {ι : Type} {K : ι → Finset T} (a : ι → Fin 2) (z : ConnSlot K) : Fin 2 :=
  Sum.elim (fun x => if x.2 then 1 else 0) (fun b => cond b (flip2 (a z.1)) (a z.1)) z.2

section connector
variable {ι : Type} [Finite ι] {K : ι → Finset T} {s t : ι → T}

theorem connColour_allowed (hs : ∀ i, s i ∉ K i) (ht : ∀ i, t i ∉ K i)
    (h1 : ∀ i, M.Indep (insert (s i) (K i) : Finset T)) (h2 : ∀ i, M.Indep (insert (t i) (K i) : Finset T))
    (a : ι → Fin 2) : Allowed (indepSys M) (Sigma.fst : ConnSlot K → ι) (connType s t) (connColour a) := by
  intro i j
  rw [cnt_mem_indepSys]
  constructor
  · rintro ⟨i₁, s₁⟩ hs₁ ⟨i₂, s₂⟩ hs₂ h
    obtain ⟨h1, h2⟩ := mem_cls.1 (mem_coe.1 hs₁)
    obtain ⟨h3, h4⟩ := mem_cls.1 (mem_coe.1 hs₂)
    have h1 : i₁ = i := h1
    have h3 : i₂ = i := h3
    subst h1 h3
    have hx : ∀ (x : {x // x ∈ K i₂}) (b : Bool), (x : T) ≠ cond b (t i₂) (s i₂) := by
      rintro ⟨x, hx⟩ b h
      cases b
      · exact hs i₂ (by have h : x = s i₂ := h; exact h ▸ hx)
      · exact ht i₂ (by have h : x = t i₂ := h; exact h ▸ hx)
    rcases s₁ with ⟨x, k⟩ | b <;> rcases s₂ with ⟨y, k'⟩ | b'
    · have hxy : x = y := Subtype.ext h
      have h5 : (if k then (1 : Fin 2) else 0) = if k' then 1 else 0 := h2.trans h4.symm
      have : k = k' := by revert h5; cases k <;> cases k' <;> decide
      rw [hxy, this]
    · exact absurd h (hx x b')
    · exact absurd h.symm (hx y b)
    · have h5 : cond b (flip2 (a i₂)) (a i₂) = cond b' (flip2 (a i₂)) (a i₂) := h2.trans h4.symm
      rw [cond_flip2_inj _ _ _ h5]
  · refine (show M.Indep ((if a i = j then insert (s i) (K i) else insert (t i) (K i) : Finset T) : Set T) by
      split_ifs; exacts [h1 i, h2 i]).subset ?_
    rintro _ ⟨⟨i₁, z⟩, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_cls.1 (mem_coe.1 hz)
    have h1 : i₁ = i := h1
    subst h1
    rcases z with ⟨x, k⟩ | b
    · rw [mem_coe]; split_ifs <;> exact mem_insert_of_mem x.2
    · have h2 : cond b (flip2 (a i₁)) (a i₁) = j := h2
      cases b
      · have h2 : a i₁ = j := h2
        rw [ite_eq_left h2]; exact mem_coe.2 (mem_insert_self _ _)
      · have h3 : a i₁ ≠ j := by
          rw [← h2]; change a i₁ ≠ flip2 (a i₁); generalize a i₁ = x; revert x; decide
        rw [ite_eq_right h3]; exact mem_coe.2 (mem_insert_self _ _)

theorem connector_ne (h3 : ∀ i, s i = t i ∨ ¬ M.Indep (insert (s i) (insert (t i) (K i)) : Finset T))
    {d : ConnSlot K → Fin 2} (hd : Allowed (indepSys M) (Sigma.fst : ConnSlot K → ι) (connType s t) d) (i : ι) :
    d ⟨i, .inr false⟩ ≠ d ⟨i, .inr true⟩ := by
  intro h
  obtain ⟨h1, h2⟩ := cnt_mem_indepSys.1 (hd i (d ⟨i, .inr true⟩))
  rcases h3 i with h3 | h3
  · have := h1 (mem_coe.2 (mem_cls.2 ⟨rfl, h⟩)) (mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) h3
    have := Sum.inr_injective (eq_of_heq (Sigma.mk.inj this).2)
    cases this
  · refine h3 (h2.subset fun x hx => ?_)
    rcases mem_insert.1 (mem_coe.1 hx) with rfl | hx
    · exact ⟨⟨i, .inr false⟩, mem_coe.2 (mem_cls.2 ⟨rfl, h⟩), rfl⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨⟨i, .inr true⟩, mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩), rfl⟩
    have h4 : d ⟨i, .inl (⟨x, hx⟩, false)⟩ ≠ d ⟨i, .inl (⟨x, hx⟩, true)⟩ := by
      intro h4
      have := (cnt_mem_indepSys.1 (hd i (d ⟨i, .inl (⟨x, hx⟩, true)⟩))).1 (mem_coe.2 (mem_cls.2 ⟨rfl, h4⟩))
        (mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) rfl
      have := Sum.inl_injective (eq_of_heq (Sigma.mk.inj this).2)
      cases congrArg Prod.snd this
    by_cases h5 : d ⟨i, .inl (⟨x, hx⟩, false)⟩ = d ⟨i, .inr true⟩
    · exact ⟨_, mem_coe.2 (mem_cls.2 ⟨rfl, h5⟩), rfl⟩
    · exact ⟨⟨i, .inl (⟨x, hx⟩, true)⟩, mem_coe.2 (mem_cls.2 ⟨rfl, by omega⟩), rfl⟩

omit [DecidableEq T] in
theorem card_connSlot [Finite T] : Nat.card (ConnSlot K) ≤ Nat.card ι * (2 * Nat.card T + 2) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← smul_eq_mul,
    ← card_univ, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
  have := card_le_univ (K i); omega

end connector

theorem allowed_of_split' {B B' X : Finset T} (hX : X ∈ splits M B B') (c : Slot B B' → Fin 2)
    (hc : ∀ s, c s = slotColour X s) : Allowed (indepSys M) (fun _ : Slot B B' => ()) slotType c := by
  rw [show c = slotColour X from funext hc]; exact allowed_of_split hX

theorem proper_slotColour {W : Type} [Finite W] {β : W → Pair M} {X : W → Finset T}
    (hX : ∀ w, X w ∈ splits M (β w).1.1 (β w).1.2) : Proper β fun s => slotColour (X s.1) s.2 := by
  rw [proper_iff]
  intro w
  exact allowed_of_split' (hX w) _ fun s => rfl

theorem exists_proper {W : Type} [Finite W] (β : W → Pair M) : ∃ c, Proper β c := by
  have h : ∀ w, ∃ X, X ∈ splits M (β w).1.1 (β w).1.2 := fun w =>
    ⟨_, sdiff_mem_splits (β w).2.1 (β w).2.2⟩
  choose X hX using h
  exact ⟨_, proper_slotColour hX⟩

/-- **Lemma 3.3.** For a connected matroid every system is equivalent to a typed graph whose stars are covered by two
independent sets, and whose size is linear in the size of the system. -/
theorem realise [Finite T] (hconn : Connected M) {W ι : Type} [Finite W] [Finite ι] (β : W → Pair M)
    (p q : ι → Port β) (hpq : Function.Injective (Sum.elim p q)) : ∃ G : TypedGraph T,
      Nat.card G.E ≤ Nat.card (Port β) + Nat.card ι * (2 * Nat.card T + 2) ∧ G.Coverable (indepSys M) 2 ∧
        (G.Colourable (indepSys M) 2 ↔ ∃ c, Solves β p q c) := by
  classical
  choose K hKs hKt hK1 hK2 hK3 using fun i => exists_connector hconn (isNonloop_portType (p i)) (isNonloop_portType (q i))
  let mR : ι ⊕ ι → ConnSlot K := Sum.elim (fun i => ⟨i, .inr false⟩) fun i => ⟨i, .inr true⟩
  have hmR : Function.Injective mR := by
    rintro (i | i) (j | j) h
    · exact congrArg _ (congrArg Sigma.fst h)
    · have h1 : i = j := congrArg Sigma.fst h
      subst h1
      cases Sum.inr_injective (eq_of_heq (Sigma.mk.inj h).2)
    · have h1 : i = j := congrArg Sigma.fst h
      subst h1
      cases Sum.inr_injective (eq_of_heq (Sigma.mk.inj h).2)
    · exact congrArg _ (congrArg Sigma.fst h)
  obtain ⟨c₀, hbase⟩ := exists_proper β
  have hcol := fun a => connColour_allowed hKs hKt hK1 hK2 a
  obtain ⟨G, hcard, hcov, hiff⟩ := exists_slotGraph (indepSys_isLowerSet M) Sigma.fst Sigma.fst (portType β)
    (connType (fun i => portType β (p i)) fun i => portType β (q i)) (Sum.elim p q) mR hpq hmR
    (by rintro (i | i) <;> rfl) _ (connColour fun _ => 0) hbase (hcol _)
  refine ⟨G, hcard.trans (Nat.add_le_add_left card_connSlot _), hcov, hiff.trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, d, hc, hd, hcd⟩
    refine ⟨c, hc, fun i => ?_⟩
    have h1 : c (p i) = d ⟨i, .inr false⟩ := hcd (.inl i)
    have h2 : c (q i) = d ⟨i, .inr true⟩ := hcd (.inr i)
    rw [h1, h2]; exact connector_ne hK3 hd i
  · rintro ⟨c, hc, hcd⟩
    refine ⟨c, connColour fun i => c (p i), hc, hcol _, ?_⟩
    rintro (i | i)
    · rfl
    · exact (eq_flip2 _ _).1 (hcd i).symm

end Trailcore
