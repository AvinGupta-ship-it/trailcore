import Trailcore.Closure
import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Obstructions

Theorem 5: if the pairs of some set of disjoint pairs in a block minor of a connected matroid are never
all separated by a valid split, the matroid does not have property `K_2`.
-/

namespace Trailcore

variable {T : Type}

/-- Any two elements of the ground set lie in a common circuit. -/
def Connected (M : Matroid T) : Prop :=
  ∀ s ∈ M.E, ∀ t ∈ M.E, s ≠ t → ∃ C, M.IsCircuit C ∧ s ∈ C ∧ t ∈ C

/-- **Theorem 5.** The pairs `{p i, q i}` are disjoint pairs in the ground set `B ∆ B'` of a block minor,
and no valid split separates all of them. Then `M` does not have property `K_2`. -/
theorem not_konigN_of_unseparated [Finite T] [DecidableEq T] {M : Matroid T} (hconn : Connected M)
    {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) {ι : Type} [Finite ι]
    (p q : ι → T) (hpq : Function.Injective (Sum.elim p q)) (hp : ∀ i, p i ∈ symmDiff B B')
    (hq : ∀ i, q i ∈ symmDiff B B') (h : ∀ X ∈ splits M B B', ∃ i, (p i ∈ X ↔ q i ∈ X)) :
    ¬ KonigN (indepSys M) 2 := by
  classical
  intro hK
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hne : ∀ i, p i ≠ q i := fun i e => by
    have := hpq (a₁ := .inl i) (a₂ := .inr i) e; cases this
  have hE : ∀ t ∈ symmDiff B B', t ∈ M.E := by
    intro t ht
    rcases Finset.mem_symmDiff.1 ht with h | h
    · exact hB.subset_ground (Finset.mem_coe.2 h.1)
    · exact hB'.subset_ground (Finset.mem_coe.2 h.1)
  choose C hC hpC hqC using fun i => hconn (p i) (hE _ (hp i)) (q i) (hE _ (hq i)) (hne i)
  -- left: one vertex whose star contains `B ∆ B'` once and `B ∩ B'` twice
  let SL := {t // t ∈ symmDiff B B'} ⊕ ({t // t ∈ B ∩ B'} × Bool)
  let τL : SL → T := Sum.elim (fun t => t) (fun z => z.1)
  let l : SL → Fin 2 := Sum.elim (fun t => if (t : T) ∈ B then 0 else 1) (fun z => if z.2 then 1 else 0)
  -- right: one vertex for every pair, whose star contains `p, q` once and the rest of a circuit twice
  let SR := Σ i, {t // t ∈ C i} × Bool
  let ex : SR → Prop := fun s => ((s.2.1 : T) = p s.1 ∨ (s.2.1 : T) = q s.1) ∧ s.2.2 = true
  let vR : SR → ι × Option T := fun s => if ex s then (s.1, some s.2.1) else (s.1, none)
  let τR : SR → T := fun s => s.2.1
  let r : SR → Fin 2 := fun s =>
    if (s.2.1 : T) = p s.1 then 0 else if (s.2.1 : T) = q s.1 then 1 else if s.2.2 then 1 else 0
  let mL : ι ⊕ ι → SL := Sum.elim (fun i => .inl ⟨p i, hp i⟩) (fun i => .inl ⟨q i, hq i⟩)
  let mR : ι ⊕ ι → SR := Sum.elim (fun i => ⟨i, ⟨p i, hpC i⟩, false⟩) (fun i => ⟨i, ⟨q i, hqC i⟩, false⟩)
  have hvn : ∀ s i, vR s = (i, none) ↔ ¬ ex s ∧ s.1 = i := by
    intro s i; by_cases h : ex s <;> simp [vR, h]
  have hvs : ∀ s i t, vR s = (i, some t) ↔ ex s ∧ s.1 = i ∧ (s.2.1 : T) = t := by
    intro s i t; by_cases h : ex s <;> simp [vR, h]
  have hl : Allowed (indepSys M) (fun _ : SL => ()) τL l := by
    rintro ⟨⟩ i
    rw [cnt_mem_indepSys]
    constructor
    · rintro (⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩) hs (⟨y, hy⟩ | ⟨⟨y, hy⟩, k'⟩) hs' he
      · have : x = y := he
        subst this; rfl
      · have : x = y := he
        subst this
        simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx hy; tauto
      · have : x = y := he
        subst this
        simp only [Finset.mem_symmDiff, Finset.mem_inter] at hx hy; tauto
      · have : x = y := he
        subst this
        have h1 := (mem_cls.1 (Finset.mem_coe.1 hs)).2
        have h2 := (mem_cls.1 (Finset.mem_coe.1 hs')).2
        have h3 : (if k then (1 : Fin 2) else 0) = if k' then 1 else 0 := h1.trans h2.symm
        have : k = k' := by revert h3; cases k <;> cases k' <;> decide
        rw [this]
    · refine (show M.Indep ((if i = 0 then B else B' : Finset T) : Set T) by
        split_ifs; exacts [hB.indep, hB'.indep]).subset ?_
      rintro _ ⟨s, hs, rfl⟩
      have h1 := (mem_cls.1 (Finset.mem_coe.1 hs)).2
      subst h1
      rcases s with ⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩
      · have := Finset.mem_symmDiff.1 hx
        by_cases hxB : x ∈ B
        · simp [τL, l, hxB]
        · simp only [τL, l, hxB, Sum.elim_inl, ite_false, Finset.mem_coe]
          simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]; tauto
      · have := Finset.mem_inter.1 hx
        cases k <;> simp [τL, l, this.1, this.2]
  have hr : Allowed (indepSys M) vR τR r := by
    rintro ⟨i, _ | t⟩ j
    · rw [cnt_mem_indepSys]
      constructor
      · rintro ⟨i₁, x, k⟩ hs ⟨i₂, y, k'⟩ hs' he
        obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 hs')
        rw [hvn] at h1 h3
        obtain ⟨h1, rfl⟩ := h1
        obtain ⟨h3, h5⟩ := h3
        simp only at h5
        subst h5
        have hxy : x = y := Subtype.ext he
        subst hxy
        by_cases hx : (x : T) = p i₂ ∨ (x : T) = q i₂
        · have e1 : k = false := by
            by_contra hk; exact h1 ⟨hx, by simpa using hk⟩
          have e2 : k' = false := by
            by_contra hk; exact h3 ⟨hx, by simpa using hk⟩
          rw [e1, e2]
        · rw [not_or] at hx
          simp only [r, hx.1, hx.2, ite_false] at h2 h4
          have : k = k' := by
            have h3 := h2.trans h4.symm
            revert h3; cases k <;> cases k' <;> simp
          rw [this]
      · refine (show M.Indep (C i \ {if j = 0 then q i else p i}) by
          split_ifs
          exacts [(hC i).sdiff_singleton_indep (hqC i), (hC i).sdiff_singleton_indep (hpC i)]).subset ?_
        rintro _ ⟨⟨i₁, x, k⟩, hs, rfl⟩
        obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
        rw [hvn] at h1
        obtain ⟨h1, rfl⟩ := h1
        refine ⟨x.2, fun hx => ?_⟩
        have hx : (x : T) = if j = 0 then q i₁ else p i₁ := hx
        subst h2
        by_cases hxp : (x : T) = p i₁
        · simp only [r, hxp, ite_true] at hx; exact hne i₁ hx
        · by_cases hxq : (x : T) = q i₁
          · have : (1 : Fin 2) ≠ 0 := by decide
            simp only [r, hxq, ite_true, ite_false, (hne i₁).symm, this] at hx
          · split_ifs at hx
            · exact hxq hx
            · exact hxp hx
    · rw [cnt_mem_indepSys]
      constructor
      · rintro ⟨i₁, x, k⟩ hs ⟨i₂, y, k'⟩ hs' _
        have h1 := (mem_cls.1 (Finset.mem_coe.1 hs)).1
        have h3 := (mem_cls.1 (Finset.mem_coe.1 hs')).1
        rw [hvs] at h1 h3
        obtain ⟨⟨_, h1⟩, rfl, h2⟩ := h1
        obtain ⟨⟨_, h3⟩, h5, h4⟩ := h3
        simp only at h1 h2 h3 h4 h5
        subst h5 h1 h3
        rw [Subtype.ext (h2.trans h4.symm)]
      · by_cases ht : ∃ s, vR s = (i, some t)
        · obtain ⟨⟨i₁, x, k⟩, hs⟩ := ht
          rw [hvs] at hs
          obtain ⟨_, rfl, h2⟩ := hs
          have hx : t ∈ C i₁ := h2 ▸ x.2
          -- a circuit with two elements contains no loop
          have hnl : M.Indep {t} := by
            by_cases htp : t = p i₁
            · refine ((hC i₁).sdiff_singleton_indep (hqC i₁)).subset ?_
              rintro y rfl; exact ⟨hx, fun e => hne i₁ (htp.symm.trans e)⟩
            · refine ((hC i₁).sdiff_singleton_indep (hpC i₁)).subset ?_
              rintro y rfl; exact ⟨hx, htp⟩
          refine hnl.subset ?_
          rintro _ ⟨s, hs, rfl⟩
          have h3 := (mem_cls.1 (Finset.mem_coe.1 hs)).1
          rw [hvs] at h3; exact h3.2.2
        · have : τR '' (cls vR r (i, some t) j) = ∅ := by
            rw [Set.image_eq_empty]
            ext s
            simp only [Finset.mem_coe, Set.mem_empty_iff_false, iff_false]
            intro hs; exact ht ⟨s, (mem_cls.1 hs).1⟩
          rw [this]; exact M.empty_indep
  obtain ⟨c, d, hc, hd, hcd⟩ := hK.slots (indepSys_isLowerSet M) (fun _ : SL => ()) vR τL τR mL mR
    (by
      rintro (i | i) (j | j) e
      · exact congrArg _ (Sum.inl_injective (hpq (a₁ := .inl i) (a₂ := .inl j)
          (congrArg Subtype.val (Sum.inl_injective e))))
      · have := hpq (a₁ := .inl i) (a₂ := .inr j) (congrArg Subtype.val (Sum.inl_injective e)); cases this
      · have := hpq (a₁ := .inr i) (a₂ := .inl j) (congrArg Subtype.val (Sum.inl_injective e)); cases this
      · exact congrArg _ (Sum.inr_injective (hpq (a₁ := .inr i) (a₂ := .inr j)
          (congrArg Subtype.val (Sum.inl_injective e)))))
    (by
      have key : ∀ x y, mR x = mR y → (mR x).1 = (mR y).1 ∧ τR (mR x) = τR (mR y) :=
        fun x y e => ⟨congrArg Sigma.fst e, congrArg τR e⟩
      rintro (i | i) (j | j) e <;> obtain ⟨h1, h2⟩ := key _ _ e
      · exact congrArg _ h1
      · have h1 : i = j := h1
        subst h1; exact absurd h2 (hne i)
      · have h1 : i = j := h1
        subst h1; exact absurd h2.symm (hne i)
      · exact congrArg _ h1)
    (by rintro (i | i) <;> rfl) l r hl hr
  -- the red slots of the left vertex form a valid split
  let F : Fin 2 → Finset T := fun j => (cls (fun _ : SL => ()) c () j).image τL
  have hF : ∀ j t, t ∈ F j ↔ ∃ s, τL s = t ∧ c s = j := by
    intro j t; simp only [F, Finset.mem_image, mem_cls, true_and]
    constructor <;> rintro ⟨s, h1, h2⟩ <;> exact ⟨s, h2, h1⟩
  have hFi : ∀ j, M.Indep (F j : Set T) := by
    intro j
    have := (cnt_mem_indepSys.1 (hc () j)).2
    rwa [← Finset.coe_image] at this
  have hZ : ∀ t (ht : t ∈ B ∩ B'), c (.inr (⟨t, ht⟩, false)) ≠ c (.inr (⟨t, ht⟩, true)) := by
    intro t ht e
    have := (cnt_mem_indepSys.1 (hc () (c (.inr (⟨t, ht⟩, true))))).1
      (Finset.mem_coe.2 (mem_cls.2 ⟨rfl, e⟩)) (Finset.mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) rfl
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
        simp only [Finset.mem_symmDiff, Finset.mem_inter] at ht hx; tauto
    · intro h1; exact ⟨_, rfl, h1⟩
  have hFB : ∀ j, M.IsBase (F j : Set T) := by
    refine isBase_of_cover hB hB' hFi ?_ (Finset.subset_inter (hZF 0) (hZF 1))
    intro t ht
    by_cases h1 : t ∈ B ∩ B'
    · exact Finset.mem_union_left _ (hZF 0 h1)
    · have h2 : t ∈ symmDiff B B' := by
        simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union] at *; tauto
      rw [Finset.mem_union, hSF 0 t h2, hSF 1 t h2]; exact hfin2 _
  have hFsub : ∀ j, F j ⊆ B ∪ B' := by
    intro j t ht
    obtain ⟨⟨x, hx⟩ | ⟨⟨x, hx⟩, k⟩, rfl, _⟩ := (hF j t).1 ht
    · have := Finset.mem_symmDiff.1 hx
      simp only [τL, Sum.elim_inl, Finset.mem_union]; tauto
    · exact Finset.mem_union_left _ (Finset.mem_inter.1 hx).1
  let X : Finset T := (symmDiff B B').filter fun t => t ∈ F 0
  have hX : X ∈ splits M B B' := by
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · convert hFB 0 using 2
      ext t
      have h1 := @hZF 0 t
      have h2 := @hFsub 0 t
      simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_inter] at *
      tauto
    · convert hFB 1 using 2
      ext t
      have h1 := @hZF 1 t
      have h2 := @hFsub 1 t
      have h3 : t ∈ symmDiff B B' → (t ∈ F 1 ↔ t ∉ F 0) := by
        intro ht; rw [hSF 0 t ht, hSF 1 t ht]; omega
      simp only [X, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_symmDiff,
        Finset.mem_inter] at *
      tauto
  -- the two slots of a pair have different colours
  have hsep : ∀ i, c (.inl ⟨p i, hp i⟩) ≠ c (.inl ⟨q i, hq i⟩) := by
    intro i e
    have e1 : c (.inl ⟨p i, hp i⟩) = d ⟨i, ⟨p i, hpC i⟩, false⟩ := hcd (.inl i)
    have e2 : c (.inl ⟨q i, hq i⟩) = d ⟨i, ⟨q i, hqC i⟩, false⟩ := hcd (.inr i)
    set j := d ⟨i, ⟨p i, hpC i⟩, false⟩ with hj
    have hdj : d ⟨i, ⟨q i, hqC i⟩, false⟩ = j := by rw [← e2, ← e, e1]
    obtain ⟨hinj, hind⟩ := cnt_mem_indepSys.1 (hd (i, none) j)
    refine (hC i).dep.not_indep (hind.subset fun x hx => ?_)
    have hv : ∀ k, (x ≠ p i ∧ x ≠ q i) ∨ k = false → vR ⟨i, ⟨x, hx⟩, k⟩ = (i, none) := by
      intro k hk
      rw [hvn]
      refine ⟨fun hex => ?_, rfl⟩
      obtain ⟨h1, h2⟩ := hex
      simp only at h1 h2
      rcases hk with hk | hk
      · tauto
      · rw [hk] at h2; cases h2
    by_cases hxp : x = p i
    · subst hxp; exact ⟨_, Finset.mem_coe.2 (mem_cls.2 ⟨hv false (.inr rfl), rfl⟩), rfl⟩
    by_cases hxq : x = q i
    · subst hxq; exact ⟨_, Finset.mem_coe.2 (mem_cls.2 ⟨hv false (.inr rfl), hdj⟩), rfl⟩
    have hne' : d ⟨i, ⟨x, hx⟩, false⟩ ≠ d ⟨i, ⟨x, hx⟩, true⟩ := by
      intro e3
      have := (cnt_mem_indepSys.1 (hd (i, none) (d ⟨i, ⟨x, hx⟩, true⟩))).1
        (Finset.mem_coe.2 (mem_cls.2 ⟨hv false (.inr rfl), e3⟩))
        (Finset.mem_coe.2 (mem_cls.2 ⟨hv true (.inl ⟨hxp, hxq⟩), rfl⟩)) rfl
      have h4 : (false : Bool) = true := by
        have := eq_of_heq (Sigma.mk.inj this).2
        exact congrArg Prod.snd this
      cases h4
    by_cases h1 : d ⟨i, ⟨x, hx⟩, false⟩ = j
    · exact ⟨_, Finset.mem_coe.2 (mem_cls.2 ⟨hv false (.inr rfl), h1⟩), rfl⟩
    · exact ⟨⟨i, ⟨x, hx⟩, true⟩,
        Finset.mem_coe.2 (mem_cls.2 ⟨hv true (.inl ⟨hxp, hxq⟩), by omega⟩), rfl⟩
  obtain ⟨i, hi⟩ := h X hX
  have h1 : p i ∈ X ↔ c (.inl ⟨p i, hp i⟩) = 0 := by
    rw [← hSF 0 _ (hp i)]; simp only [X, Finset.mem_filter, hp i, true_and]
  have h2 : q i ∈ X ↔ c (.inl ⟨q i, hq i⟩) = 0 := by
    rw [← hSF 0 _ (hq i)]; simp only [X, Finset.mem_filter, hq i, true_and]
  have h3 := hsep i
  rw [h1, h2] at hi
  omega

end Trailcore
