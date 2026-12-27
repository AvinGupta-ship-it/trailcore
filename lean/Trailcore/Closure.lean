import Trailcore.Slots
import Trailcore.Konig
import Mathlib.Combinatorics.Matroid.Dual
import Mathlib.Combinatorics.Matroid.Loop
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Combinatorics.Matroid.Minor.Order

/-!
# Closure properties

Proposition 3.4: the Kőnig property is closed under deletion, duality, contraction and direct sums.
-/

namespace Trailcore

open scoped Matroid

variable {T : Type}

/-- If two independent sets contain `B ∪ B'` in their union and `B ∩ B'` in their intersection, for bases
`B` and `B'`, both are bases. -/
theorem isBase_of_cover [Finite T] [DecidableEq T] {M : Matroid T} {B B' : Finset T}
    (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) {F : Fin 2 → Finset T}
    (hF : ∀ j, M.Indep (F j : Set T)) (hU : B ∪ B' ⊆ F 0 ∪ F 1) (hI : B ∩ B' ⊆ F 0 ∩ F 1) (j : Fin 2) :
    M.IsBase (F j : Set T) := by
  have hle : ∀ j, (F j).card ≤ B.card := by
    intro j
    obtain ⟨B₁, hB₁, hsub⟩ := (hF j).exists_isBase_superset
    have h1 := hB₁.ncard_eq_ncard_of_isBase hB
    have h2 := Set.ncard_le_ncard hsub (Set.toFinite B₁)
    rwa [h1, Set.ncard_coe_finset, Set.ncard_coe_finset] at h2
  have h01 : B.card = B'.card := by
    have := hB.ncard_eq_ncard_of_isBase hB'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  have hcard : (F j).card = B.card := by
    have h1 := Finset.card_union_add_card_inter (F 0) (F 1)
    have h2 := Finset.card_union_add_card_inter B B'
    have h3 := Finset.card_le_card hU
    have h4 := Finset.card_le_card hI
    have h5 := hle 0
    have h6 := hle 1
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> omega
  obtain ⟨B₁, hB₁, hsub⟩ := (hF j).exists_isBase_superset
  have h1 := hB₁.ncard_eq_ncard_of_isBase hB
  have : (F j : Set T) = B₁ := Set.eq_of_subset_of_ncard_le hsub
    (by rw [h1, Set.ncard_coe_finset, Set.ncard_coe_finset, hcard]) (Set.toFinite B₁)
  rw [this]; exact hB₁

/-- One side of the duality argument: the stars of a graph with types in `M✶` become stars with types in
`M`. Loops of `M` are relabelled by a fixed non-loop `t₀`. -/
theorem exists_dual_side [Finite T] {M : Matroid T} {t₀ : T} (ht₀ : M.IsNonloop t₀) {E V : Type}
    [Finite E] [Finite V] (f : E → V) (τ : E → T) (l : E → Fin 2) (hl : Allowed (indepSys M✶) f τ l) :
    ∃ (S V' : Type) (_ : Finite S) (_ : Finite V') (v' : S → V') (τ' : S → T) (a : E → S)
      (l' : S → Fin 2), Function.Injective a ∧ Allowed (indepSys M) v' τ' l' ∧
      (∀ e, (M.IsNonloop (τ e) → τ' (a e) = τ e) ∧ (¬ M.IsNonloop (τ e) → τ' (a e) = t₀)) ∧
      ∀ c : S → Fin 2, Allowed (indepSys M) v' τ' c → Allowed (indepSys M✶) f τ (c ∘ a) := by
  classical
  have := Fintype.ofFinite T
  have hB : ∀ (v : V) (i : Fin 2), ∃ B : Finset T, M.IsBase (B : Set T) ∧
      ∀ e ∈ cls f l v i, τ e ∈ M.E ∧ τ e ∉ B := by
    intro v i
    obtain ⟨B, hB, hsub⟩ := (cnt_mem_indepSys.1 (hl v i)).2.exists_isBase_superset
    refine ⟨(Set.toFinite (M.E \ B)).toFinset, by
      rw [Set.Finite.coe_toFinset]; exact hB.compl_isBase_of_dual, fun e he => ?_⟩
    have h1 := hsub ⟨e, he, rfl⟩
    exact ⟨hB.subset_ground h1, by simp [h1]⟩
  choose B hB hBl using hB
  have hBe : ∀ e, τ e ∈ M.E ∧ τ e ∉ B (f e) (l e) := fun e => hBl _ _ e (mem_cls.2 ⟨rfl, rfl⟩)
  have hinj : ∀ e e', f e = f e' → l e = l e' → τ e = τ e' → e = e' := by
    intro e e' h1 h2 h3
    exact (cnt_mem_indepSys.1 (hl (f e) (l e))).1 (mem_cls.2 ⟨rfl, rfl⟩)
      (mem_cls.2 ⟨h1.symm, h2.symm⟩) h3
  have hBnl : ∀ v i t, t ∈ B v i → M.IsNonloop t := fun v i t ht =>
    (hB v i).indep.isNonloop_of_mem ht
  -- `t` lies in exactly one, in both, or in none of the two bases of `M` at `v`
  let one : V → T → Prop := fun v t => (t ∈ B v 0 ∧ t ∉ B v 1) ∨ (t ∉ B v 0 ∧ t ∈ B v 1)
  let both : V → T → Prop := fun v t => t ∈ B v 0 ∧ t ∈ B v 1
  let ζ : T → T := fun t => if M.IsNonloop t then t else t₀
  have hζ : ∀ t, M.IsNonloop (ζ t) := fun t => by
    by_cases h : M.IsNonloop t <;> simp [ζ, h, ht₀]
  let S := V × T × Bool
  let main : S → Prop := fun s => (one s.1 s.2.1 ∧ s.2.2 = false) ∨ both s.1 s.2.1
  let v' : S → V × Option T := fun s => if main s then (s.1, none) else (s.1, some s.2.1)
  let l' : S → Fin 2 := fun s =>
    if one s.1 s.2.1 ∧ s.2.2 = false then (if s.2.1 ∈ B s.1 0 then 0 else 1)
    else (if s.2.2 then 1 else 0)
  let a : E → S := fun e => (f e, τ e, if one (f e) (τ e) then false else (l e == 1))
  have hmainv : ∀ s v, v' s = (v, none) ↔ main s ∧ s.1 = v := by
    intro s v; by_cases h : main s <;> simp [v', h]
  have hsidev : ∀ s v t, v' s = (v, some t) ↔ ¬ main s ∧ s.1 = v ∧ s.2.1 = t := by
    intro s v t; by_cases h : main s <;> simp [v', h]
  have hmainnl : ∀ s, main s → ζ s.2.1 = s.2.1 := by
    rintro ⟨v, t, k⟩ h
    have : M.IsNonloop t := by
      rcases h with ⟨(h | h), _⟩ | h
      · exact hBnl v 0 t h.1
      · exact hBnl v 1 t h.2
      · exact hBnl v 0 t h.1
    simp [ζ, this]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hnotboth : ∀ e, ¬ both (f e) (τ e) := by
    intro e h
    rcases hfin2 (l e) with h0 | h0 <;> have h1 := (hBe e).2 <;> rw [h0] at h1
    · exact h1 h.1
    · exact h1 h.2
  have honel : ∀ e e', f e = f e' → τ e = τ e' → one (f e) (τ e) → l e = l e' := by
    intro e e' h1 h2 h3
    have h4 := (hBe e).2
    have h5 := (hBe e').2
    rw [← h1, ← h2] at h5
    rcases hfin2 (l e) with h0 | h0 <;> rcases hfin2 (l e') with h0' | h0' <;>
      rw [h0] at h4 <;> rw [h0'] at h5 <;> rw [h0, h0'] <;> simp only [one] at h3 <;> tauto
  have hbeq : ∀ x y : Fin 2, (x == 1) = (y == 1) → x = y := by decide
  have hainj : Function.Injective a := by
    intro e e' h
    have h1 : f e = f e' := congrArg (fun s : S => s.1) h
    have h2 : τ e = τ e' := congrArg (fun s : S => s.2.1) h
    have h3 : (if one (f e) (τ e) then false else (l e == 1)) =
      if one (f e') (τ e') then false else (l e' == 1) := congrArg (fun s : S => s.2.2) h
    rw [← h1, ← h2] at h3
    by_cases h4 : one (f e) (τ e)
    · exact hinj e e' h1 (honel e e' h1 h2 h4) h2
    · simp only [h4, ite_false] at h3
      exact hinj e e' h1 (hbeq _ _ h3) h2
  refine ⟨S, V × Option T, inferInstance, inferInstance, v', fun s => ζ s.2.1, a, l', hainj, ?_, ?_, ?_⟩
  · -- the prescribed colouring of the slots
    rintro ⟨v, _ | t⟩ i
    · rw [cnt_mem_indepSys]
      have hcol : ∀ s, main s → s.1 = v → l' s = i → s.2.1 ∈ B v i := by
        rintro ⟨w, t, k⟩ hs rfl hi
        by_cases h1 : one w t ∧ k = false
        · simp only [l', h1, and_self, ite_true] at hi
          by_cases h2 : t ∈ B w 0
          · simp only [h2, ite_true] at hi; subst hi; exact h2
          · simp only [h2, ite_false] at hi; subst hi
            rcases h1.1 with h3 | h3
            · exact absurd h3.1 h2
            · exact h3.2
        · have h2 : both w t := by rcases hs with h | h; exacts [absurd h h1, h]
          rcases hfin2 i with rfl | rfl
          · exact h2.1
          · exact h2.2
      constructor
      · intro s hs s' hs' he
        obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 hs')
        rw [hmainv] at h1 h3
        simp only [hmainnl _ h1.1, hmainnl _ h3.1] at he
        obtain ⟨w, t, k⟩ := s
        obtain ⟨w', t', k'⟩ := s'
        obtain ⟨hm, rfl⟩ := h1
        obtain ⟨hm', h5⟩ := h3
        simp only at h5 he
        subst h5 he
        by_cases h6 : one w' t
        · have hnb : ¬ both w' t := by simp only [one, both] at h6 ⊢; tauto
          have h7 : k = false := by rcases hm with h | h; exacts [h.2, absurd h hnb]
          have h8 : k' = false := by rcases hm' with h | h; exacts [h.2, absurd h hnb]
          rw [h7, h8]
        · simp only [l', h6, false_and, ite_false] at h2 h4
          have : k = k' := by revert h2 h4; cases k <;> cases k' <;> simp <;> intro h <;> simp [← h]
          rw [this]
      · refine (hB v i).indep.subset ?_
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        rw [hmainv] at h1
        simp only [hmainnl _ h1.1]
        exact Finset.mem_coe.2 (hcol s h1.1 h1.2 h2)
    · rw [cnt_mem_indepSys]
      constructor
      · intro s hs s' hs' _
        obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 hs')
        rw [hsidev] at h1 h3
        obtain ⟨w, x, k⟩ := s
        obtain ⟨w', x', k'⟩ := s'
        obtain ⟨hm, h5, h6⟩ := h1
        obtain ⟨hm', h7, h8⟩ := h3
        simp only at h5 h6 h7 h8
        subst h5 h6 h7 h8
        have e1 : ¬ (one w' x' ∧ k = false) := fun h => hm (.inl h)
        have e2 : ¬ (one w' x' ∧ k' = false) := fun h => hm' (.inl h)
        simp only [l', e1, e2, ite_false] at h2 h4
        have : k = k' := by revert h2 h4; cases k <;> cases k' <;> simp <;> intro h <;> simp [← h]
        rw [this]
      · refine (hζ t).indep.subset ?_
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨h1, _⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        rw [hsidev] at h1
        simp only [h1.2.2, Set.mem_singleton_iff]
  · intro e
    exact ⟨fun h => by simp [a, ζ, h], fun h => by simp [a, ζ, h]⟩
  · intro c hc v i
    -- the types of the two colour classes at the main vertex are bases of `M`
    let F : Fin 2 → Finset T := fun j => (cls v' c (v, none) j).image fun s => ζ s.2.1
    have hF : ∀ j t, t ∈ F j ↔ ∃ k, main (v, t, k) ∧ c (v, t, k) = j := by
      intro j t
      simp only [F, Finset.mem_image, mem_cls, hmainv]
      constructor
      · rintro ⟨⟨w, x, k⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
        rw [hmainnl _ h1] at h4
        simp only at h2 h4
        subst h2 h4
        exact ⟨k, h1, h3⟩
      · rintro ⟨k, h1, h2⟩
        exact ⟨(v, t, k), ⟨⟨h1, rfl⟩, h2⟩, hmainnl _ h1⟩
    have hFi : ∀ j, M.Indep (F j : Set T) := by
      intro j
      have := (cnt_mem_indepSys.1 (hc (v, none) j)).2
      rwa [← Finset.coe_image] at this
    have hU : B v 0 ∪ B v 1 ⊆ F 0 ∪ F 1 := by
      intro t ht
      have hm : main (v, t, false) := by
        simp only [main, one, both, Finset.mem_union] at ht ⊢; tauto
      rw [Finset.mem_union, hF, hF]
      rcases hfin2 (c (v, t, false)) with h | h
      · exact .inl ⟨false, hm, h⟩
      · exact .inr ⟨false, hm, h⟩
    have hI : B v 0 ∩ B v 1 ⊆ F 0 ∩ F 1 := by
      intro t ht
      have hb : both v t := Finset.mem_inter.1 ht
      have hne : c (v, t, false) ≠ c (v, t, true) := by
        intro h
        have := (cnt_mem_indepSys.1 (hc (v, none) (c (v, t, true)))).1
          (Finset.mem_coe.2 (mem_cls.2 ⟨(hmainv (v, t, false) v).2 ⟨.inr hb, rfl⟩, h⟩))
          (Finset.mem_coe.2 (mem_cls.2 ⟨(hmainv (v, t, true) v).2 ⟨.inr hb, rfl⟩, rfl⟩)) rfl
        exact Bool.false_ne_true (congrArg (fun s : S => s.2.2) this)
      rw [Finset.mem_inter, hF, hF]
      rcases hfin2 (c (v, t, false)) with h | h <;> rcases hfin2 (c (v, t, true)) with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact ⟨⟨false, .inr hb, h⟩, ⟨true, .inr hb, h'⟩⟩
      · exact ⟨⟨true, .inr hb, h'⟩, ⟨false, .inr hb, h⟩⟩
      · exact absurd (h.trans h'.symm) hne
    have hFB : ∀ j, M.IsBase (F j : Set T) := isBase_of_cover (hB v 0) (hB v 1) hFi hU hI
    rw [cnt_mem_indepSys]
    constructor
    · intro e he e' he' ht
      obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 he)
      obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 he')
      apply hainj
      by_cases ho : one v (τ e)
      · have e1 : a e = (v, τ e, false) := by simp only [a, h1, ho, ite_true]
        have e2 : a e' = (v, τ e, false) := by simp only [a, h3, ← ht, ho, ite_true]
        rw [e1, e2]
      · have hnm : ∀ k, ¬ main (v, τ e, k) := by
          have h5 := hnotboth e
          rw [h1] at h5
          rintro k (h | h)
          · exact ho h.1
          · exact h5 h
        have s1 : v' (a e) = (v, some (τ e)) := (hsidev _ _ _).2 ⟨by
          have := hnm (a e).2.2; simpa only [a, h1] using this, h1, rfl⟩
        have s2 : v' (a e') = (v, some (τ e)) := (hsidev _ _ _).2 ⟨by
          have := hnm (a e').2.2; simpa only [a, h3, ← ht] using this, h3, ht.symm⟩
        refine (cnt_mem_indepSys.1 (hc (v, some (τ e)) i)).1
          (Finset.mem_coe.2 (mem_cls.2 ⟨s1, h2⟩)) (Finset.mem_coe.2 (mem_cls.2 ⟨s2, h4⟩)) ?_
        show ζ (τ e) = ζ (τ e'); rw [ht]
    · -- the types of colour `i` avoid the basis formed by the other colour
      obtain ⟨j, hj⟩ : ∃ j, j ≠ i := by rcases hfin2 i with rfl | rfl; exacts [⟨1, by decide⟩, ⟨0, by decide⟩]
      refine (hFB j).compl_isBase_dual.indep.subset ?_
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 he)
      refine ⟨(hBe e).1, fun hm => ?_⟩
      obtain ⟨k, hk, hck⟩ := (hF j _).1 (Finset.mem_coe.1 hm)
      have h5 := hnotboth e
      rw [h1] at h5
      rcases hk with ⟨ho, hk⟩ | hk
      · simp only at ho hk
        have e1 : a e = (v, τ e, false) := by simp only [a, h1, ho, ite_true]
        rw [hk] at hck
        have h6 : c (a e) = i := h2
        rw [e1] at h6
        exact hj (hck.symm.trans h6)
      · exact h5 hk

/-- The Kőnig property is closed under duality. -/
theorem Konig.dual [Finite T] {M : Matroid T} (h : Konig M) : Konig M✶ := by
  classical
  intro n
  refine konigN_of_two (indepSys_isLowerSet _) ?_ n
  intro G hG
  by_cases hnl : ∃ t₀, M.IsNonloop t₀
  · obtain ⟨t₀, ht₀⟩ := hnl
    obtain ⟨l, hl⟩ := exists_allowed hG.1
    obtain ⟨r, hr⟩ := exists_allowed hG.2
    obtain ⟨S, V, _, _, vL, τL, a, l', ha, hl', hta, hbL⟩ := exists_dual_side ht₀ G.left G.type l hl
    obtain ⟨S', V', _, _, vR, τR, b, r', hb, hr', htb, hbR⟩ := exists_dual_side ht₀ G.right G.type r hr
    obtain ⟨c, d, hc, hd, hcd⟩ := (h 2).slots (indepSys_isLowerSet M) vL vR τL τR a b ha hb (by
      intro e
      by_cases hn : M.IsNonloop (G.type e)
      · rw [(hta e).1 hn, (htb e).1 hn]
      · rw [(hta e).2 hn, (htb e).2 hn]) l' r' hl' hr'
    refine ⟨c ∘ a, hbL c hc, ?_⟩
    have : c ∘ a = d ∘ b := funext hcd
    rw [this]; exact hbR d hd
  · -- `M` has rank zero, so `M✶` is free and strongly base reorderable
    have hM : ∀ B, M.IsBase B → B = ∅ := by
      intro B hB
      by_contra hne
      obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.1 hne
      exact hnl ⟨t, hB.indep.isNonloop_of_mem ht⟩
    have hre : Reroutable M✶ := by
      intro B B' hB hB'
      have e1 := hM _ hB.compl_isBase_of_dual
      have e2 := hM _ hB'.compl_isBase_of_dual
      have hBE : (B : Set T) = M.E := (Set.sdiff_eq_empty.1 e1).antisymm' hB.subset_ground
      have hBE' : (B' : Set T) = M.E := (Set.sdiff_eq_empty.1 e2).antisymm' hB'.subset_ground
      obtain rfl : B = B' := by exact_mod_cast hBE.trans hBE'.symm
      refine ⟨_, ?_, isRerouting_of_pairing (symmDiff B B) id (by simp) (by simp) (by simp)⟩
      rintro X ⟨h1, _⟩
      obtain rfl : X = ∅ := by simpa using h1
      refine ⟨h1, ?_, ?_⟩ <;> simpa using hB
    exact hre.konig 2 G hG

theorem konig_dual_iff [Finite T] {M : Matroid T} : Konig M✶ ↔ Konig M :=
  ⟨fun h => by simpa using h.dual, Konig.dual⟩

/-- The Kőnig property is closed under deletion. -/
theorem Konig.delete {M : Matroid T} (h : Konig M) (X : Set T) : Konig (M ＼ X) := by
  have hiff : ∀ {E : Type} (τ : E → T) (A : Finset E), cnt τ A ∈ indepSys (M ＼ X) ↔
      cnt τ A ∈ indepSys M ∧ ∀ e ∈ A, τ e ∉ X := by
    intro E τ A
    rw [cnt_mem_indepSys, cnt_mem_indepSys, Matroid.delete_indep_iff, Set.disjoint_left]
    simp only [Set.mem_image, Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      and_assoc]
  intro n G hG
  have hG' : G.Coverable (indepSys M) n :=
    ⟨fun v => (hG.1 v).imp fun c hc i => ((hiff _ _).1 (hc i)).1,
      fun v => (hG.2 v).imp fun c hc i => ((hiff _ _).1 (hc i)).1⟩
  have hX : ∀ e, G.type e ∉ X := by
    intro e
    obtain ⟨c, hc⟩ := hG.1 (G.left e)
    exact ((hiff _ _).1 (hc (c e))).2 e (mem_cls.2 ⟨rfl, rfl⟩)
  obtain ⟨c, h1, h2⟩ := h n G hG'
  exact ⟨c, fun v i => (hiff _ _).2 ⟨h1 v i, fun e _ => hX e⟩,
    fun v i => (hiff _ _).2 ⟨h2 v i, fun e _ => hX e⟩⟩

/-- The Kőnig property is closed under contraction. -/
theorem Konig.contract [Finite T] {M : Matroid T} (h : Konig M) (X : Set T) : Konig (M ／ X) :=
  (h.dual.delete X).dual

/-- The Kőnig property is closed under minors. -/
theorem Konig.minor [Finite T] {M N : Matroid T} (h : Konig M) (hN : N ≤m M) : Konig N := by
  obtain ⟨C, D, rfl⟩ := hN
  exact (h.contract C).delete D

theorem mem_cls_val {E V : Type} [Finite E] {p : E → Prop} {n : ℕ} (f : E → V) (c : E → Fin n) (v : V)
    (i : Fin n) (e : {e // p e}) :
    e ∈ cls (fun e : {e // p e} => f e) (fun e : {e // p e} => c e) v i ↔ (e : E) ∈ cls f c v i := by
  rw [mem_cls, mem_cls]

/-- Restriction of a class to the edges with types in one summand. -/
theorem cnt_restrict {T' : Type} {K : Matroid T'} {M : Matroid T} (ι : T → T')
    (hK : ∀ I, K.Indep I → M.Indep (ι ⁻¹' I)) {E V : Type} [Finite E] {p : E → Prop} (τ : E → T')
    (τ' : {e // p e} → T) (hτ : ∀ e : {e // p e}, τ e = ι (τ' e)) {n : ℕ} (f : E → V) (c : E → Fin n) (v : V)
    (i : Fin n) (h : cnt τ (cls f c v i) ∈ indepSys K) :
    cnt τ' (cls (fun e : {e // p e} => f e) (fun e : {e // p e} => c e) v i) ∈ indepSys M := by
  rw [cnt_mem_indepSys] at h ⊢
  refine ⟨fun e he e' he' ht => Subtype.ext (h.1 ?_ ?_ ?_), (hK _ h.2).subset ?_⟩
  · exact Finset.mem_coe.2 ((mem_cls_val f c v i e).1 (Finset.mem_coe.1 he))
  · exact Finset.mem_coe.2 ((mem_cls_val f c v i e').1 (Finset.mem_coe.1 he'))
  · rw [hτ, hτ, ht]
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨e, Finset.mem_coe.2 ((mem_cls_val f c v i e).1 (Finset.mem_coe.1 he)), hτ e⟩

theorem cnt_join {T' : Type} {M : Matroid T} {N : Matroid T'} {E V : Type} [Finite E] (τ : E → T ⊕ T')
    {τM : {e // ∃ t, τ e = .inl t} → T} {τN : {e // ∃ t, τ e = .inr t} → T'}
    (hτM : ∀ e, τ e.1 = .inl (τM e)) (hτN : ∀ e, τ e.1 = .inr (τN e)) {n : ℕ} (f : E → V)
    (c : E → Fin n) (v : V) (i : Fin n)
    (h1 : cnt τM (cls (fun e : {e // ∃ t, τ e = .inl t} => f e) (fun e => c e) v i) ∈ indepSys M)
    (h2 : cnt τN (cls (fun e : {e // ∃ t, τ e = .inr t} => f e) (fun e => c e) v i) ∈ indepSys N) :
    cnt τ (cls f c v i) ∈ indepSys (M.sum N) := by
  rw [cnt_mem_indepSys] at h1 h2
  rw [cnt_mem_indepSys, Matroid.sum_indep_iff]
  refine ⟨?_, h1.2.subset ?_, h2.2.subset ?_⟩
  · intro e he e' he' ht
    have he := Finset.mem_coe.1 he
    have he' := Finset.mem_coe.1 he'
    rcases hs : τ e with t | t
    · have g : ∃ t, τ e = .inl t := ⟨t, hs⟩
      have g' : ∃ t, τ e' = .inl t := ⟨t, ht ▸ hs⟩
      have := h1.1 (Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e, g⟩).2 he))
        (Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e', g'⟩).2 he'))
        (Sum.inl_injective ((hτM ⟨e, g⟩).symm.trans (ht.trans (hτM ⟨e', g'⟩))))
      exact congrArg Subtype.val this
    · have g : ∃ t, τ e = .inr t := ⟨t, hs⟩
      have g' : ∃ t, τ e' = .inr t := ⟨t, ht ▸ hs⟩
      have := h2.1 (Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e, g⟩).2 he))
        (Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e', g'⟩).2 he'))
        (Sum.inr_injective ((hτN ⟨e, g⟩).symm.trans (ht.trans (hτN ⟨e', g'⟩))))
      exact congrArg Subtype.val this
  · rintro t ⟨e, he, ht⟩
    exact ⟨⟨e, t, ht⟩, Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e, t, ht⟩).2 (Finset.mem_coe.1 he)),
      Sum.inl_injective ((hτM ⟨e, t, ht⟩).symm.trans ht)⟩
  · rintro t ⟨e, he, ht⟩
    exact ⟨⟨e, t, ht⟩, Finset.mem_coe.2 ((mem_cls_val f c v i ⟨e, t, ht⟩).2 (Finset.mem_coe.1 he)),
      Sum.inr_injective ((hτN ⟨e, t, ht⟩).symm.trans ht)⟩

/-- The Kőnig property is closed under direct sums. -/
theorem Konig.sum {T' : Type} {M : Matroid T} {N : Matroid T'} (hM : Konig M) (hN : Konig N) :
    Konig (M.sum N) := by
  classical
  intro n
  -- property `K_n` without the bundled graph
  have unb : ∀ {T : Type} {D : Set (T → ℕ)}, KonigN D n → ∀ (E L R : Type) [Finite E] [Finite L]
      [Finite R] (f : E → L) (g : E → R) (τ : E → T) (l r : E → Fin n), Allowed D f τ l →
      Allowed D g τ r → ∃ c : E → Fin n, Allowed D f τ c ∧ Allowed D g τ c := by
    intro T D h E L R _ _ _ f g τ l r hl hr
    exact h ⟨E, L, R, f, g, τ⟩ ⟨fun v => ⟨l, hl v⟩, fun v => ⟨r, hr v⟩⟩
  have main : ∀ (E L R : Type) [Finite E] [Finite L] [Finite R] (f : E → L) (g : E → R)
      (τ : E → T ⊕ T') (l r : E → Fin n), Allowed (indepSys (M.sum N)) f τ l →
      Allowed (indepSys (M.sum N)) g τ r →
      ∃ c : E → Fin n, Allowed (indepSys (M.sum N)) f τ c ∧ Allowed (indepSys (M.sum N)) g τ c := by
    intro E L R _ _ _ f g τ l r hl hr
    -- the edges with types in `M` and those with types in `N` are coloured separately
    choose τM hτM using fun e : {e // ∃ t, τ e = .inl t} => e.2
    choose τN hτN using fun e : {e // ∃ t, τ e = .inr t} => e.2
    obtain ⟨cM, hM1, hM2⟩ := unb (hM n) _ L R (fun e : {e // ∃ t, τ e = .inl t} => f e)
      (fun e => g e) τM (fun e => l e) (fun e => r e)
      (fun v i => cnt_restrict Sum.inl (fun I h => ((M.sum_indep_iff N).1 h).1) τ τM hτM f l v i (hl v i))
      (fun v i => cnt_restrict Sum.inl (fun I h => ((M.sum_indep_iff N).1 h).1) τ τM hτM g r v i (hr v i))
    obtain ⟨cN, hN1, hN2⟩ := unb (hN n) _ L R (fun e : {e // ∃ t, τ e = .inr t} => f e)
      (fun e => g e) τN (fun e => l e) (fun e => r e)
      (fun v i => cnt_restrict Sum.inr (fun I h => ((M.sum_indep_iff N).1 h).2) τ τN hτN f l v i (hl v i))
      (fun v i => cnt_restrict Sum.inr (fun I h => ((M.sum_indep_iff N).1 h).2) τ τN hτN g r v i (hr v i))
    have hside : ∀ e, (¬ ∃ t, τ e = .inl t) → ∃ t, τ e = .inr t := by
      intro e h
      rcases ht : τ e with t | t
      · exact absurd ⟨t, ht⟩ h
      · exact ⟨t, rfl⟩
    let c : E → Fin n := fun e =>
      if h : ∃ t, τ e = .inl t then cM ⟨e, h⟩ else cN ⟨e, hside e h⟩
    have hcM : (fun e : {e // ∃ t, τ e = .inl t} => c e) = cM := funext fun e => by
      have h := e.2; simp only [c, h, dite_true, Subtype.coe_eta]
    have hcN : (fun e : {e // ∃ t, τ e = .inr t} => c e) = cN := funext fun e => by
      have h : ¬ ∃ t, τ e = .inl t := by
        rintro ⟨t, ht⟩; rw [hτN] at ht; cases ht
      simp only [c, h, dite_false, Subtype.coe_eta]
    refine ⟨c, fun v i => cnt_join τ hτM hτN f c v i ?_ ?_, fun v i =>
      cnt_join τ hτM hτN g c v i ?_ ?_⟩
    · rw [hcM]; exact hM1 v i
    · rw [hcN]; exact hN1 v i
    · rw [hcM]; exact hM2 v i
    · rw [hcN]; exact hN2 v i
  intro G hG
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  exact main _ _ _ G.left G.right G.type l r hl hr

end Trailcore
