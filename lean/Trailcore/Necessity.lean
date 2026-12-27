import Trailcore.Slots
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The constraint must be a matroid

Lemma 2.1 and Theorem 2: a down-closed set system with property `K_2` is the family of independent sets
of a matroid.
-/

namespace Trailcore

variable {T : Type}

/-- The vectors allowed by a set system. -/
def setSys (𝓘 : Set (Finset T)) : Set (T → ℕ) :=
  {x | (∀ t, x t ≤ 1) ∧ ∃ F ∈ 𝓘, ∀ t, x t ≠ 0 ↔ t ∈ F}

theorem cnt_mem_setSys [DecidableEq T] {E : Type*} {𝓘 : Set (Finset T)} {τ : E → T} {A : Finset E} :
    cnt τ A ∈ setSys 𝓘 ↔ Set.InjOn τ A ∧ A.image τ ∈ 𝓘 := by
  classical
  have h1 : (∀ t, cnt τ A t ≤ 1) ↔ Set.InjOn τ A := by
    simp only [cnt, Finset.card_le_one, Finset.mem_filter]
    constructor
    · intro h e he e' he' hee; exact h (τ e) e ⟨he, rfl⟩ e' ⟨he', hee.symm⟩
    · rintro h t e ⟨he, rfl⟩ e' ⟨he', h2⟩; exact h he he' h2.symm
  have h2 : ∀ t, cnt τ A t ≠ 0 ↔ t ∈ A.image τ := by
    intro t
    simp only [cnt, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_image]
    push Not; rfl
  show (_ ∧ _) ↔ _
  rw [h1]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, h2⟩⟩
  rintro ⟨F, hF, h⟩
  convert hF
  ext t; rw [← h2, h]

theorem setSys_isLowerSet [DecidableEq T] {𝓘 : Set (Finset T)}
    (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) : IsLowerSet (setSys 𝓘) := by
  classical
  rintro x y hxy ⟨h1, F, hF, h2⟩
  refine ⟨fun t => (hxy t).trans (h1 t), F.filter (fun t => y t ≠ 0), hdown F hF _
    (Finset.filter_subset _ _), fun t => ?_⟩
  rw [Finset.mem_filter, ← h2]
  have h3 : y t ≤ x t := hxy t
  constructor
  · intro h; exact ⟨by omega, h⟩
  · exact fun h => h.2

/-- The local exchange property that remains when Lemma 2.1 fails to find a bad configuration. -/
def LocalExchange [DecidableEq T] (𝓘 : Set (Finset T)) : Prop :=
  ∀ (Z : Finset T) (a b c : T), a ∉ Z → b ∉ Z → c ∉ Z → a ≠ b → a ≠ c → b ≠ c →
    insert a Z ∈ 𝓘 → insert b (insert c Z) ∈ 𝓘 →
    insert a (insert b Z) ∈ 𝓘 ∨ insert a (insert c Z) ∈ 𝓘

/-- **Lemma 2.1**, in contrapositive form: local exchange implies augmentation. -/
theorem LocalExchange.augment [DecidableEq T] {𝓘 : Set (Finset T)}
    (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) (h : LocalExchange 𝓘) :
    ∀ I J : Finset T, I ∈ 𝓘 → J ∈ 𝓘 → I.card < J.card → ∃ j ∈ J, j ∉ I ∧ insert j I ∈ 𝓘 := by
  suffices H : ∀ n, ∀ I J : Finset T, (I \ J).card = n → I ∈ 𝓘 → J ∈ 𝓘 → I.card < J.card →
      ∃ j ∈ J, j ∉ I ∧ insert j I ∈ 𝓘 from fun I J => H _ I J rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I J hn hI hJ hlt
    by_cases hsub : I ⊆ J
    · obtain ⟨j, hj, hjI⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨j, hj, hjI, hdown J hJ _ (Finset.insert_subset hj hsub)⟩
    · obtain ⟨i, hi, hiJ⟩ := Finset.not_subset.1 hsub
      have hc1 : (I.erase i).card + 1 = I.card := Finset.card_erase_add_one hi
      have hs1 : ((I.erase i) \ J).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) subset_rfl)]
        exact ⟨i, Finset.mem_sdiff.2 ⟨hi, hiJ⟩, by simp⟩
      obtain ⟨j₁, hj₁, hn₁, hI₁⟩ := ih _ hs1 (I.erase i) J rfl
        (hdown I hI _ (Finset.erase_subset _ _)) hJ (by omega)
      have hj₁i : j₁ ≠ i := fun e => hiJ (e ▸ hj₁)
      have hj₁I : j₁ ∉ I := fun h => hn₁ (Finset.mem_erase.2 ⟨hj₁i, h⟩)
      have hs2 : (insert j₁ (I.erase i)) \ J = (I.erase i) \ J := by
        rw [Finset.insert_sdiff_of_mem _ hj₁]
      obtain ⟨j₂, hj₂, hn₂, hI₂⟩ := ih _ hs1 (insert j₁ (I.erase i)) J (by rw [hs2]) hI₁ hJ
        (by rw [Finset.card_insert_of_notMem hn₁]; omega)
      have hj₂i : j₂ ≠ i := fun e => hiJ (e ▸ hj₂)
      rw [Finset.mem_insert, not_or] at hn₂
      have hj₂I : j₂ ∉ I := fun h => hn₂.2 (Finset.mem_erase.2 ⟨hj₂i, h⟩)
      have e1 : insert i (I.erase i) = I := Finset.insert_erase hi
      rcases h (I.erase i) i j₂ j₁ (by simp) hn₂.2 hn₁ (Ne.symm hj₂i) (Ne.symm hj₁i) hn₂.1
        (by rw [e1]; exact hI) hI₂ with h1 | h1
      · refine ⟨j₂, hj₂, hj₂I, ?_⟩
        rwa [Finset.insert_comm, e1] at h1
      · refine ⟨j₁, hj₁, hj₁I, ?_⟩
        rwa [Finset.insert_comm, e1] at h1

/-- The gadget of Theorem 2: property `K_2` implies local exchange. -/
theorem LocalExchange.of_konig [DecidableEq T] {𝓘 : Set (Finset T)}
    (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) (h : KonigN (setSys 𝓘) 2) : LocalExchange 𝓘 := by
  classical
  intro Z a b c haZ hbZ hcZ hab hac hbc h1 h2
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  -- the star: one edge of each type `a, b, c` and two of each type in `Z`
  let Slot := Fin 3 ⊕ (Z × Bool)
  let τ : Slot → T := Sum.elim ![a, b, c] (fun z => z.1)
  let l₀ : Slot → Fin 2 := Sum.elim ![0, 1, 1] (fun z => if z.2 then 1 else 0)
  -- the prescribed colouring of this star is allowed
  have good : ∀ (S V : Type) [Finite S] (f : S → V) (v : V) (g : S → Slot) (hg : Set.InjOn g {s | f s = v})
      (l : S → Fin 2), (∀ s, f s = v → l s = l₀ (g s)) → ∀ i,
      cnt (fun s => τ (g s)) (cls f l v i) ∈ setSys 𝓘 := by
    intro S V _ f v g hg l hl i
    rw [cnt_mem_setSys]
    have hz : ∀ z : Z, (z : T) ≠ a ∧ (z : T) ≠ b ∧ (z : T) ≠ c := fun z =>
      ⟨fun e => haZ (e ▸ z.2), fun e => hbZ (e ▸ z.2), fun e => hcZ (e ▸ z.2)⟩
    have inj0 : ∀ x y : Slot, l₀ x = l₀ y → τ x = τ y → x = y := by
      rintro (x | ⟨x, k⟩) (y | ⟨y, k'⟩) h3 h4
      · fin_cases x <;> fin_cases y <;> simp_all [τ, l₀]
      · have := hz y; fin_cases x <;> simp_all [τ]
      · have := hz x; fin_cases y <;> simp_all [τ, eq_comm]
      · have hxy : x = y := Subtype.ext h4
        subst hxy
        cases k <;> cases k' <;> simp_all [l₀]
    constructor
    · intro s hs s' hs' he
      obtain ⟨e1, e2⟩ := mem_cls.1 (Finset.mem_coe.1 hs)
      obtain ⟨e3, e4⟩ := mem_cls.1 (Finset.mem_coe.1 hs')
      refine hg e1 e3 (inj0 _ _ ?_ he)
      rw [← hl s e1, ← hl s' e3, e2, e4]
    · refine hdown (if i = 0 then insert a Z else insert b (insert c Z)) (by split_ifs <;> assumption) _ ?_
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨e1, e2⟩ := mem_cls.1 hs
      rw [hl s e1] at e2
      generalize g s = x at e2 ⊢
      subst e2
      rcases x with x | ⟨x, k⟩
      · fin_cases x <;> simp [τ, l₀]
      · cases k <;> simp [τ, l₀]
  -- in every allowed colouring `a` is separated from `b` and from `c`
  have node : ∀ (S V : Type) [Finite S] (f : S → V) (v : V) (g : Slot → S) (hg : ∀ x, f (g x) = v)
      (hginj : Function.Injective g) (τ' : S → T) (hτ : ∀ x, τ' (g x) = τ x) (d : S → Fin 2),
      (∀ i, cnt τ' (cls f d v i) ∈ setSys 𝓘) →
      d (g (.inl 0)) ≠ d (g (.inl 1)) ∧ d (g (.inl 0)) ≠ d (g (.inl 2)) := by
    intro S V _ f v g hg hginj τ' hτ d hd
    have hboth : ∀ (z : Z) (i : Fin 2), ∃ k, d (g (.inr (z, k))) = i := by
      intro z i
      by_contra hcon
      push Not at hcon
      have h3 : d (g (.inr (z, false))) = d (g (.inr (z, true))) := by
        have := hcon false; have := hcon true; omega
      obtain ⟨hinj, _⟩ := cnt_mem_setSys.1 (hd (d (g (.inr (z, true)))))
      have h4 := hinj (Finset.mem_coe.2 (mem_cls.2 ⟨hg (.inr (z, false)), h3⟩))
        (Finset.mem_coe.2 (mem_cls.2 ⟨hg (.inr (z, true)), rfl⟩)) (by rw [hτ, hτ]; rfl)
      have h5 := Sum.inr_injective (hginj h4)
      simp at h5
    have key : ∀ k : Fin 3, d (g (.inl 0)) = d (g (.inl k)) → insert a (insert (![a, b, c] k) Z) ∈ 𝓘 := by
      intro k hk
      obtain ⟨_, hI⟩ := cnt_mem_setSys.1 (hd (d (g (.inl 0))))
      refine hdown _ hI _ ?_
      intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Finset.mem_image.2 ⟨g (.inl 0), mem_cls.2 ⟨hg _, rfl⟩, by rw [hτ]; rfl⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Finset.mem_image.2 ⟨g (.inl k), mem_cls.2 ⟨hg _, hk.symm⟩, by rw [hτ]; rfl⟩
      · obtain ⟨k', hk'⟩ := hboth ⟨t, ht⟩ (d (g (.inl 0)))
        exact Finset.mem_image.2 ⟨g (.inr (⟨t, ht⟩, k')), mem_cls.2 ⟨hg _, hk'⟩, by rw [hτ]; rfl⟩
    exact ⟨fun e => n1 (key 1 e), fun e => n2 (key 2 e)⟩
  -- two left copies of the star, one right copy, and a right vertex with two edges of type `b`
  let SR := Slot ⊕ Bool
  let mL : Fin 4 → Bool × Slot := ![(false, .inl 2), (true, .inl 0), (false, .inl 1), (true, .inl 1)]
  let mR : Fin 4 → SR := ![.inl (.inl 2), .inl (.inl 0), .inr false, .inr true]
  let vR : SR → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let τR : SR → T := Sum.elim τ (fun _ => b)
  let r : SR → Fin 2 := Sum.elim l₀ (fun k => if k then 1 else 0)
  obtain ⟨c', d', hc, hd, hm⟩ := h.slots (setSys_isLowerSet hdown) (Prod.fst : Bool × Slot → Bool) vR
    (fun s => τ s.2) τR mL mR (by
      intro x y; fin_cases x <;> fin_cases y <;> simp [mL] <;>
        exact fun e => absurd (Sum.inl_injective e) (by decide)) (by
      intro x y; fin_cases x <;> fin_cases y <;> simp [mR] <;> intro e
      · exact absurd (Sum.inl_injective (Sum.inl_injective e)) (by decide)
      · exact absurd (Sum.inl_injective (Sum.inl_injective e)) (by decide)
      · exact absurd (Sum.inr_injective e) (by decide)
      · exact absurd (Sum.inr_injective e) (by decide)) (by
      intro m; fin_cases m <;> simp [mL, mR, τ, τR]) (fun s => l₀ s.2) r
    (fun v i => good _ _ Prod.fst v Prod.snd (by
      rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' e; simp only [Set.mem_ofPred_eq] at hx hx' e; simp [hx, hx', e])
      _ (fun _ _ => rfl) i)
    (by
      rintro (_ | _) i
      · have := good SR Bool vR false (Sum.elim id (fun _ => .inl 0)) (by
          rintro (x | x) hx (y | y) hy e
          · exact congrArg _ e
          · cases hy
          · cases hx
          · cases hx) r (by
          rintro (x | x) hx
          · rfl
          · cases hx) i
        have e : cnt τR (cls vR r false i) =
            cnt (fun s => τ ((Sum.elim id (fun _ => .inl 0) : SR → Slot) s)) (cls vR r false i) := by
          refine cnt_congr ?_
          rintro (x | x) hx
          · rfl
          · cases (mem_cls.1 hx).1
        rw [e]; exact this
      · rw [cnt_mem_setSys]
        constructor
        · rintro (x | x) hx (y | y) hy _
          · cases (mem_cls.1 (Finset.mem_coe.1 hx)).1
          · cases (mem_cls.1 (Finset.mem_coe.1 hx)).1
          · cases (mem_cls.1 (Finset.mem_coe.1 hy)).1
          · have h3 := (mem_cls.1 (Finset.mem_coe.1 hx)).2.trans (mem_cls.1 (Finset.mem_coe.1 hy)).2.symm
            change (if x then (1 : Fin 2) else 0) = if y then 1 else 0 at h3
            have : x = y := by revert h3; cases x <;> cases y <;> decide
            rw [this]
        · refine hdown _ h2 _ ?_
          intro t ht
          obtain ⟨x | x, hx, rfl⟩ := Finset.mem_image.1 ht
          · cases (mem_cls.1 hx).1
          · simp [τR])
  have n0 := node _ _ Prod.fst false (fun x => (false, x)) (fun _ => rfl) (fun x y h => by simpa using h)
    _ (fun _ => rfl) c' (hc false)
  have n1' := node _ _ Prod.fst true (fun x => (true, x)) (fun _ => rfl) (fun x y h => by simpa using h)
    _ (fun _ => rfl) c' (hc true)
  have n2' := node _ _ vR false (fun x => (.inl x : SR)) (fun _ => rfl)
    (fun x y h => Sum.inl_injective h)
    τR (fun _ => rfl) d' (hd false)
  have n3 : d' (.inr false) ≠ d' (.inr true) := by
    intro e
    have := (cnt_mem_setSys.1 (hd true (d' (.inr true)))).1
      (Finset.mem_coe.2 (mem_cls.2 ⟨rfl, e⟩)) (Finset.mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) rfl
    exact absurd (Sum.inr_injective this) (by decide)
  have m0 : c' (false, .inl 2) = d' (.inl (.inl 2)) := hm 0
  have m1 : c' (true, .inl 0) = d' (.inl (.inl 0)) := hm 1
  have m2 : c' (false, .inl 1) = d' (.inr false) := hm 2
  have m3 : c' (true, .inl 1) = d' (.inr true) := hm 3
  change c' (false, .inl 0) ≠ c' (false, .inl 1) ∧ c' (false, .inl 0) ≠ c' (false, .inl 2) at n0
  change c' (true, .inl 0) ≠ c' (true, .inl 1) ∧ c' (true, .inl 0) ≠ c' (true, .inl 2) at n1'
  omega

/-- **Theorem 2.** A down-closed set system with property `K_2` is the family of independent sets of a
matroid. -/
theorem exists_matroid_of_konig [DecidableEq T] (𝓘 : Set (Finset T)) (hne : ∅ ∈ 𝓘)
    (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) (h : KonigN (setSys 𝓘) 2) :
    ∃ M : Matroid T, ∀ F : Finset T, M.Indep (F : Set T) ↔ F ∈ 𝓘 :=
  ⟨(IndepMatroid.ofFinset Set.univ (· ∈ 𝓘) hne (fun I J hJ hIJ => hdown J hJ I hIJ)
    (fun I J hI hJ hlt => (LocalExchange.of_konig hdown h).augment hdown I J hI hJ hlt)
    (fun _ _ => Set.subset_univ _)).matroid, fun F => by simp⟩

end Trailcore
