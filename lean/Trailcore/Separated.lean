import Trailcore.Criteria

/-!
# Separated sparse paving matroids

Theorem 9, obtained from the rerouting theorem: if the circuit-hyperplanes of a sparse paving matroid
pairwise differ in at least ten elements, then the matroid has the Kőnig property.
-/

namespace Trailcore

variable {T : Type*} [DecidableEq T]

section swap

theorem mem_image_swap {A : Finset T} {a b x : T} : x ∈ A.image (Equiv.swap a b) ↔ Equiv.swap a b x ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨_, h, by simp⟩

theorem image_swap_ne {A : Finset T} {a b : T} (h : a ∈ A ↔ b ∉ A) : A.image (Equiv.swap a b) ≠ A := by
  intro e
  have := Finset.ext_iff.1 e a
  rw [mem_image_swap, Equiv.swap_apply_left] at this
  tauto

theorem image_swap_eq {A : Finset T} {a b : T} (h : a ∈ A ↔ b ∈ A) : A.image (Equiv.swap a b) = A := by
  ext x
  rw [mem_image_swap]
  by_cases h1 : x = a
  · subst h1; rw [Equiv.swap_apply_left, h]
  · by_cases h2 : x = b
    · subst h2; rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Two different transpositions of three elements that move a set move it to different sets. -/
theorem image_swap_ne_swap {A : Finset T} {a b c : T} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : A.image (Equiv.swap a b) = A.image (Equiv.swap a c)) : (a ∈ A ↔ b ∈ A) ∧ (a ∈ A ↔ c ∈ A) := by
  have h1 := Finset.ext_iff.1 h b
  have h2 := Finset.ext_iff.1 h c
  rw [mem_image_swap, mem_image_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab.symm hbc] at h1
  rw [mem_image_swap, mem_image_swap, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at h2
  tauto

theorem bijOn_swap {φ : T → T} {X W : Finset T} (h : Set.BijOn φ X W) {a b : T} (ha : a ∈ X)
    (hb : b ∈ X) : Set.BijOn (φ ∘ Equiv.swap a b) X W := by
  refine h.comp ?_
  have hm : ∀ x ∈ X, Equiv.swap a b x ∈ X := by
    intro x hx
    by_cases h1 : x = a
    · subst h1; rwa [Equiv.swap_apply_left]
    · by_cases h2 : x = b
      · subst h2; rwa [Equiv.swap_apply_right]
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact ⟨fun x hx => Finset.mem_coe.2 (hm x (Finset.mem_coe.1 hx)), (Equiv.injective _).injOn,
    fun x hx => ⟨Equiv.swap a b x, Finset.mem_coe.2 (hm x (Finset.mem_coe.1 hx)), by simp⟩⟩

theorem image_injOn {φ : T → T} {X : Finset T} (h : Set.InjOn φ X) {A B : Finset T} (hA : A ⊆ X)
    (hB : B ⊆ X) (e : A.image φ = B.image φ) : A = B := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem φ hx)
    rwa [← h (Finset.mem_coe.2 (hB hy)) (Finset.mem_coe.2 (hA hx)) hxy]
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem φ hx)
    rwa [← h (Finset.mem_coe.2 (hA hy)) (Finset.mem_coe.2 (hB hx)) hxy]

theorem image_swap_subset {A X : Finset T} (h : A ⊆ X) {a b : T} (ha : a ∈ X) (hb : b ∈ X) :
    A.image (Equiv.swap a b) ⊆ X := by
  intro x hx
  rw [mem_image_swap] at hx
  by_cases h1 : x = a
  · subst h1; exact ha
  · by_cases h2 : x = b
    · subst h2; exact hb
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hx; exact h hx

theorem exists_bijOn {X W : Finset T} (hc : X.card = W.card) : ∃ φ : T → T, Set.BijOn φ X W := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain rfl : W = ∅ := by rw [← Finset.card_eq_zero, ← hc]; rfl
    exact ⟨id, by simp⟩
  · let e := Finset.equivOfCardEq hc
    refine ⟨fun y => if h : y ∈ X then e ⟨y, h⟩ else x, ?_, ?_, ?_⟩
    · intro y hy
      have hy := Finset.mem_coe.1 hy
      simp only [hy, dite_true]; exact Finset.mem_coe.2 (e ⟨y, hy⟩).2
    · intro y hy z hz hyz
      have hy := Finset.mem_coe.1 hy
      have hz := Finset.mem_coe.1 hz
      simp only [hy, hz, dite_true] at hyz
      exact congrArg Subtype.val (e.injective (Subtype.ext hyz))
    · intro y hy
      have hy := Finset.mem_coe.1 hy
      refine ⟨e.symm ⟨y, hy⟩, Finset.mem_coe.2 (e.symm ⟨y, hy⟩).2, ?_⟩
      simp

/-- A bijection can avoid two prescribed images. -/
theorem exists_bijOn_avoid {X W : Finset T} (hc : X.card = W.card) (A₀ B₀ A₁ B₁ : Finset T)
    (h0 : A₀ ⊆ X) (h1 : A₁ ⊆ X) (hn0 : A₀.Nonempty) (hn1 : A₁.Nonempty) (hp0 : A₀ ≠ X) (hp1 : A₁ ≠ X)
    (h3 : 3 ≤ X.card ∨ (A₁ = X \ A₀ ∧ B₁ = W \ B₀ ∧ A₀ = X \ A₁ ∧ B₀ = W \ B₁)) :
    ∃ φ : T → T, Set.BijOn φ X W ∧ A₀.image φ ≠ B₀ ∧ A₁.image φ ≠ B₁ := by
  classical
  have himg : ∀ (φ : T → T) (A : Finset T) (a b : T),
      A.image (φ ∘ Equiv.swap a b) = (A.image (Equiv.swap a b)).image φ := by
    intro φ A a b; rw [Finset.image_image]
  obtain ⟨φ, hφ⟩ := exists_bijOn hc
  -- one violated condition can be repaired without violating the other
  have main : ∀ A₀ B₀ A₁ B₁ : Finset T, A₀ ⊆ X → A₁ ⊆ X → A₀.Nonempty → A₁.Nonempty → A₀ ≠ X → A₁ ≠ X →
      (3 ≤ X.card ∨ (A₁ = X \ A₀ ∧ B₁ = W \ B₀)) → A₀.image φ = B₀ →
      ∃ φ : T → T, Set.BijOn φ X W ∧ A₀.image φ ≠ B₀ ∧ A₁.image φ ≠ B₁ := by
    intro A₀ B₀ A₁ B₁ h0 h1 hn0 hn1 hp0 hp1 h3 hv0
    have fix : ∀ {A B : Finset T} (_ : A ⊆ X) (_ : A.image φ = B) {a b : T} (_ : a ∈ X) (_ : b ∈ X)
        (_ : a ∈ A ↔ b ∉ A), A.image (φ ∘ Equiv.swap a b) ≠ B := by
      intro A B hA hv a b ha hb hs e
      rw [himg, ← hv] at e
      exact image_swap_ne hs (image_injOn hφ.injOn (image_swap_subset hA ha hb) hA e)
    obtain ⟨a, ha⟩ := hn0
    obtain ⟨c, hcX, hc0⟩ : ∃ c ∈ X, c ∉ A₀ := by
      by_contra hcon; push Not at hcon; exact hp0 (h0.antisymm hcon)
    have haX := h0 ha
    by_cases hv1 : A₁.image φ = B₁
    · -- both are violated: exchange two elements separated by both sets
      obtain ⟨x, hx, y, hy, hs0, hs1⟩ : ∃ x ∈ X, ∃ y ∈ X, (x ∈ A₀ ↔ y ∉ A₀) ∧ (x ∈ A₁ ↔ y ∉ A₁) := by
        by_cases hac : a ∈ A₁ ↔ c ∈ A₁
        · obtain ⟨z, hz, hz1⟩ : ∃ z ∈ X, (z ∈ A₁ ↔ a ∉ A₁) := by
            by_cases ha1 : a ∈ A₁
            · obtain ⟨w, hwX, hw⟩ : ∃ w ∈ X, w ∉ A₁ := by
                by_contra hcon; push Not at hcon; exact hp1 (h1.antisymm hcon)
              exact ⟨w, hwX, by simp [ha1, hw]⟩
            · obtain ⟨u, hu⟩ := hn1
              exact ⟨u, h1 hu, by simp [ha1, hu]⟩
          by_cases hz0 : z ∈ A₀
          · exact ⟨z, hz, c, hcX, by simp [hz0, hc0], by rw [hz1, hac]⟩
          · exact ⟨a, haX, z, hz, by simp [hz0, ha], by rw [hz1]; tauto⟩
        · exact ⟨a, haX, c, hcX, by simp [ha, hc0], by tauto⟩
      exact ⟨_, bijOn_swap hφ hx hy, fix h0 hv0 hx hy hs0, fix h1 hv1 hx hy hs1⟩
    · by_cases hv1' : A₁.image (φ ∘ Equiv.swap a c) = B₁
      · rcases h3 with h3 | ⟨rfl, rfl⟩
        · have hne : a ≠ c := fun e => hc0 (e ▸ ha)
          obtain ⟨z, hz, hza, hzc⟩ : ∃ z ∈ X, z ≠ a ∧ z ≠ c := by
            by_contra hcon
            push Not at hcon
            have : X ⊆ {a, c} := by
              intro z hz
              by_cases h : z = a
              · simp [h]
              · simp [hcon z hz h]
            have := Finset.card_le_card this
            have := Finset.card_le_two (a := a) (b := c)
            omega
          have hsplit : ¬ (a ∈ A₁ ↔ c ∈ A₁) := by
            intro h; apply hv1; rw [← hv1', himg, image_swap_eq h]
          by_cases hz0 : z ∈ A₀
          · refine ⟨_, bijOn_swap hφ hcX hz, fix h0 hv0 hcX hz (by tauto), fun e => ?_⟩
            rw [himg, ← hv1', himg, Equiv.swap_comm a c] at e
            have := image_injOn hφ.injOn (image_swap_subset h1 hcX hz) (image_swap_subset h1 hcX haX) e
            have := image_swap_ne_swap hzc.symm hne.symm hza this
            tauto
          · refine ⟨_, bijOn_swap hφ haX hz, fix h0 hv0 haX hz (by tauto), fun e => ?_⟩
            rw [himg, ← hv1', himg] at e
            have := image_injOn hφ.injOn (image_swap_subset h1 haX hz) (image_swap_subset h1 haX hcX) e
            have := image_swap_ne_swap hza.symm hne hzc this
            tauto
        · exfalso
          apply hv1
          rw [← hv0]
          ext y
          simp only [Finset.mem_image, Finset.mem_sdiff]
          constructor
          · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
            refine ⟨Finset.mem_coe.1 (hφ.mapsTo (Finset.mem_coe.2 hx)), ?_⟩
            rintro ⟨x', hx', e⟩
            exact hx0 (hφ.injOn (Finset.mem_coe.2 (h0 hx')) (Finset.mem_coe.2 hx) e ▸ hx')
          · rintro ⟨hy, hy0⟩
            obtain ⟨x, hx, rfl⟩ := hφ.surjOn (Finset.mem_coe.2 hy)
            exact ⟨x, ⟨Finset.mem_coe.1 hx, fun h => hy0 ⟨x, h, rfl⟩⟩, rfl⟩
      · exact ⟨_, bijOn_swap hφ haX hcX, fix h0 hv0 haX hcX (by tauto), hv1'⟩
  by_cases hv0 : A₀.image φ = B₀
  · exact main A₀ B₀ A₁ B₁ h0 h1 hn0 hn1 hp0 hp1 (h3.imp_right fun h => ⟨h.1, h.2.1⟩) hv0
  · by_cases hv1 : A₁.image φ = B₁
    · obtain ⟨ψ, h4, h5, h6⟩ :=
        main A₁ B₁ A₀ B₀ h1 h0 hn1 hn0 hp1 hp0 (h3.imp_right fun h => ⟨h.2.2.1, h.2.2.2⟩) hv1
      exact ⟨ψ, h4, h6, h5⟩
    · exact ⟨φ, hφ, hv0, hv1⟩

end swap

/-- The splits of `S` into two `ρ`-subsets outside the family `H`. -/
def goodSplits (S : Finset T) (ρ : ℕ) (H : Set (Finset T)) : Set (Finset T) :=
  {X | X ⊆ S ∧ X.card = ρ ∧ X ∉ H ∧ S \ X ∉ H}

section separated
variable {S : Finset T} {ρ : ℕ} {H : Set (Finset T)}

/-- The set obtained from `X` by exchanging `A` for `φ(A)`. -/
private def tr (X : Finset T) (φ : T → T) (A : Finset T) : Finset T := (X \ A) ∪ A.image φ

private theorem symmDiff_tr {X W : Finset T} {φ : T → T} (hφ : Set.BijOn φ X W) {A : Finset T}
    (hA : A ⊆ X) (hc : A.card ≤ 2) : (symmDiff X (tr X φ A)).card ≤ 4 := by
  have h1 : symmDiff X (tr X φ A) ⊆ A ∪ A.image φ := by
    intro x hx
    simp only [tr, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have h2 := Finset.card_le_card h1
  have h3 := Finset.card_union_le A (A.image φ)
  have h4 : (A.image φ).card ≤ A.card := Finset.card_image_le
  omega

private theorem near_eq (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) {X Y Y' : Finset T}
    (h1 : (symmDiff X Y).card ≤ 4) (h2 : (symmDiff X Y').card ≤ 4)
    (h : (Y ∈ H ∧ Y' ∈ H) ∨ (Y ⊆ S ∧ Y' ⊆ S ∧ S \ Y ∈ H ∧ S \ Y' ∈ H)) : Y = Y' := by
  have h3 : (symmDiff Y Y').card ≤ 8 := by
    have : symmDiff Y Y' ⊆ symmDiff X Y ∪ symmDiff X Y' := by
      intro x hx; simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto
    have := Finset.card_le_card this
    have := Finset.card_union_le (symmDiff X Y) (symmDiff X Y')
    omega
  rcases h with ⟨h4, h5⟩ | ⟨hY, hY', h4, h5⟩
  · by_contra hne; have := hsep _ h4 _ h5 hne; omega
  · have h6 : symmDiff (S \ Y) (S \ Y') = symmDiff Y Y' := by
      ext x
      have := @hY x
      have := @hY' x
      simp only [Finset.mem_symmDiff, Finset.mem_sdiff]; tauto
    have h7 : S \ Y = S \ Y' := by
      by_contra hne; have := hsep _ h4 _ h5 hne; rw [h6] at this; omega
    rw [← Finset.sdiff_sdiff_eq_self hY, h7, Finset.sdiff_sdiff_eq_self hY']

private theorem tr_inj {X W : Finset T} (hXW : Disjoint X W) {φ ψ : T → T} (hφ : Set.BijOn φ X W)
    (hψ : Set.BijOn ψ X W) {A B : Finset T} (hA : A ⊆ X) (hB : B ⊆ X) (h : tr X φ A = tr X ψ B) :
    A = B ∧ A.image φ = B.image ψ := by
  have hd : ∀ x ∈ X, x ∉ W := fun x h1 h2 => (Finset.disjoint_left.1 hXW) h1 h2
  have h1 : ∀ x ∈ A.image φ, x ∈ W := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_coe.1 (hφ.mapsTo (Finset.mem_coe.2 (hA hy)))
  have h2 : ∀ x ∈ B.image ψ, x ∈ W := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_coe.1 (hψ.mapsTo (Finset.mem_coe.2 (hB hy)))
  constructor <;> ext x <;> have e := Finset.ext_iff.1 h x <;> have a1 := h1 x <;> have a2 := h2 x <;>
    have a3 := hd x <;> have a4 := @hA x <;> have a5 := @hB x <;>
    simp only [tr, Finset.mem_union, Finset.mem_sdiff] at e <;> tauto

/-- Words along suitable bijections are tame, if exchanging two values among any three keeps a bijection
suitable in at least one way and only words with at least three passes can leave the family. -/
theorem tame_of_three {C : Set (Finset T)} {X : Finset T} (Ok : (T → T) → Prop)
    (three : ∀ φ, Ok φ → ∀ a b c, a ∈ X → b ∈ X → c ∈ X → a ≠ b → a ≠ c → b ≠ c →
      Ok (φ ∘ Equiv.swap a b) ∨ Ok (φ ∘ Equiv.swap a c) ∨ Ok (φ ∘ Equiv.swap b c))
    (good : ∀ φ, Ok φ → ∀ s : Word T, (s.map Prod.fst).Nodup → (∀ x ∈ s, x.1 ∈ X ∧ x.2 = φ x.1) →
      exch X s ∈ C ∨ 3 ≤ s.length) :
    ∀ n, ∀ (s : Word T) (φ : T → T), s.length = n → Ok φ → (s.map Prod.fst).Nodup →
      (∀ x ∈ s, x.1 ∈ X ∧ x.2 = φ x.1) → Tame C X s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s φ hn hφ hnd hs
    have hdel : ∀ u x v, s = u ++ x :: v → Tame (C) X (u ++ v) := by
      rintro u x v rfl
      have hsub : List.Sublist (u ++ v) (u ++ x :: v) := (List.sublist_cons_self x v).append_left u
      exact ih _ (by simp at hn ⊢; omega) _ φ rfl hφ (hnd.sublist (hsub.map _))
        (fun y hy => hs y (hsub.subset hy))
    by_cases hgood : exch X s ∈ C
    · exact .good s hdel hgood
    · have hlen : 3 ≤ s.length := (good φ hφ s hnd hs).resolve_left hgood
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, t, rfl⟩ : ∃ x y z t, s = x :: y :: z :: t := by
        match s, hlen with
        | x :: y :: z :: t, _ => exact ⟨x, y, z, t, rfl⟩
      obtain ⟨ha, ea⟩ := hs (a, a') (by simp)
      change a' = φ a at ea
      subst ea
      obtain ⟨hb, eb⟩ := hs (b, b') (by simp)
      change b' = φ b at eb
      subst eb
      obtain ⟨hc, ec⟩ := hs (c, c') (by simp)
      change c' = φ c at ec
      subst ec
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨hab, hac, hat⟩, ⟨hbc, hbt⟩, hct, htn⟩ := hnd
      have ht : ∀ x ∈ t, x.1 ∈ X ∧ x.2 = φ x.1 ∧ x.1 ≠ a ∧ x.1 ≠ b ∧ x.1 ≠ c := by
        intro x hx
        obtain ⟨h1, h2⟩ := hs x (by simp [hx])
        have h3 := List.mem_map_of_mem (f := Prod.fst) hx
        exact ⟨h1, h2, fun e => hat (e ▸ h3), fun e => hbt (e ▸ h3), fun e => hct (e ▸ h3)⟩
      simp only [List.length_cons] at hn
      rcases three φ hφ a b c ha hb hc hab hac hbc with h | h | h
      · refine .short _ ((a, φ b) :: (c, φ c) :: t) hdel (.single ⟨[], [], (c, φ c) :: t, a, φ a, b, φ b⟩) ?_
        refine ih _ (by simp only [List.length_cons]; omega) _ (φ ∘ Equiv.swap a b) rfl h ?_ ?_
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hac, hat⟩, hct, htn⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨ha, by simp⟩
          · exact ⟨hc, by simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := ht x hx
            exact ⟨h1, by simp [Equiv.swap_apply_of_ne_of_ne h3 h4, h2]⟩
      · refine .short _ ((a, φ c) :: t) hdel (.single ⟨[], [(b, φ b)], t, a, φ a, c, φ c⟩) ?_
        refine ih _ (by simp only [List.length_cons]; omega) _ (φ ∘ Equiv.swap a c) rfl h ?_ ?_
        · simp only [List.map_cons, List.nodup_cons]; exact ⟨hat, htn⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨ha, by simp⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := ht x hx
            exact ⟨h1, by simp [Equiv.swap_apply_of_ne_of_ne h3 h5, h2]⟩
      · refine .short _ ((a, φ a) :: (b, φ c) :: t) hdel
          (.single ⟨[(a, φ a)], [], t, b, φ b, c, φ c⟩) ?_
        refine ih _ (by simp only [List.length_cons]; omega) _ (φ ∘ Equiv.swap b c) rfl h ?_ ?_
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]; exact ⟨⟨hab, hat⟩, hbt, htn⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact ⟨ha, by simp [Equiv.swap_apply_of_ne_of_ne hab hac]⟩
          · exact ⟨hb, by simp⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := ht x hx
            exact ⟨h1, by simp [Equiv.swap_apply_of_ne_of_ne h4 h5, h2]⟩

/-- The set `S \ Y` or `Y` itself is in `H`. -/
private def Bad (S : Finset T) (H : Set (Finset T)) (Y : Finset T) : Prop := Y ∈ H ∨ S \ Y ∈ H

/-- A bijection is suitable if no exchange of at most two pairs is bad. -/
private def Ok (S : Finset T) (H : Set (Finset T)) (X : Finset T) (φ : T → T) : Prop :=
  Set.BijOn φ X (S \ X : Finset T) ∧ ∀ A ⊆ X, A.card ≤ 2 → ¬ Bad S H (tr X φ A)

private theorem geom (hS : S.card = 2 * ρ)
    {X : Finset T}
    (hX : X ∈ goodSplits S ρ H) {φ : T → T}
    (hφ : Set.BijOn φ X (S \ X : Finset T)) {A : Finset T} (hA : A ⊆ X) :
    A.image φ ⊆ S \ X ∧ tr X φ A ⊆ S ∧ (tr X φ A).card = ρ := by
  classical
  obtain ⟨hXS, hXc, hXH, hXH'⟩ := hX
  set W := S \ X with hW
  have hWc : W.card = ρ := by rw [hW, Finset.card_sdiff_of_subset hXS]; omega
  have hXW : Disjoint X W := Finset.disjoint_sdiff
  have hWS : W ⊆ S := Finset.sdiff_subset
  have himW : ∀ {φ : T → T}, Set.BijOn φ X W → ∀ {A}, A ⊆ X → A.image φ ⊆ W := by
    intro φ hφ A hA x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_coe.1 (hφ.mapsTo (Finset.mem_coe.2 (hA hy)))
  have htrS : ∀ {φ : T → T}, Set.BijOn φ X W → ∀ {A}, A ⊆ X → tr X φ A ⊆ S := by
    intro φ hφ A hA
    exact Finset.union_subset (Finset.sdiff_subset.trans hXS) ((himW hφ hA).trans hWS)
  have htrc : ∀ {φ : T → T}, Set.BijOn φ X W → ∀ {A}, A ⊆ X → (tr X φ A).card = ρ := by
    intro φ hφ A hA
    have h1 : Disjoint (X \ A) (A.image φ) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right (himW hφ hA) hXW)
    rw [tr, Finset.card_union_of_disjoint h1, Finset.card_sdiff_of_subset hA,
      Finset.card_image_of_injOn (hφ.injOn.mono (Finset.coe_subset.2 hA))]
    have := Finset.card_le_card hA
    omega
  exact ⟨himW hφ hA, htrS hφ hA, htrc hφ hA⟩

private theorem near_unique (hS : S.card = 2 * ρ)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) {X : Finset T}
    (hX : X ∈ goodSplits S ρ H) {φ ψ : T → T}
    (hφ : Set.BijOn φ X (S \ X : Finset T)) (hψ : Set.BijOn ψ X (S \ X : Finset T)) {A B : Finset T}
    (hA : A ⊆ X) (hB : B ⊆ X) (hAc : A.card ≤ 2) (hBc : B.card ≤ 2)
    (h : (tr X φ A ∈ H ∧ tr X ψ B ∈ H) ∨ (S \ tr X φ A ∈ H ∧ S \ tr X ψ B ∈ H)) :
    A = B ∧ A.image φ = B.image ψ := by
  refine tr_inj Finset.disjoint_sdiff hφ hψ hA hB
    (near_eq (S := S) hsep (symmDiff_tr hφ hA hAc) (symmDiff_tr hψ hB hBc) ?_)
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨(geom hS hX hφ hA).2.1, (geom hS hX hψ hB).2.1, h.1, h.2⟩

private theorem exists_ok (hS : S.card = 2 * ρ)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) {X : Finset T}
    (hX : X ∈ goodSplits S ρ H) :
    ∃ φ, Ok S H X φ := by
  have nu := @near_unique T _ S ρ H hS hsep X hX
  have himW : ∀ {φ : T → T}, Set.BijOn φ X (S \ X : Finset T) → ∀ {A}, A ⊆ X → A.image φ ⊆ S \ X :=
    fun hφ _ hA => (geom hS hX hφ hA).1
  have htrS : ∀ {φ : T → T}, Set.BijOn φ X (S \ X : Finset T) → ∀ {A}, A ⊆ X → tr X φ A ⊆ S :=
    fun hφ _ hA => (geom hS hX hφ hA).2.1
  classical
  obtain ⟨hXS, hXc, hXH, hXH'⟩ := hX
  set W := S \ X with hW
  have hWc : W.card = ρ := by rw [hW, Finset.card_sdiff_of_subset hXS]; omega
  have hXW : Disjoint X W := Finset.disjoint_sdiff
  have hWS : W ⊆ S := Finset.sdiff_subset
  have base : ∀ φ : T → T, Set.BijOn φ X W → ∀ A ⊆ X, Bad S H (tr X φ A) → A.Nonempty ∧ A ≠ X := by
    intro φ hφ A hA hbad
    constructor
    · rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rcases hbad with h | h <;> simp only [tr, Finset.sdiff_empty, Finset.image_empty,
        Finset.union_empty] at h
      · exact hXH h
      · exact hXH' h
    · rintro rfl
      have e : tr A φ A = W := by
        have : A.image φ = W := by
          apply Finset.coe_injective; rw [Finset.coe_image]; exact hφ.image_eq
        simp [tr, this]
      rw [e] at hbad
      rcases hbad with h | h
      · exact hXH' h
      · rw [hW, Finset.sdiff_sdiff_eq_self hXS] at h; exact hXH h
  -- the bad sets near `X`: at most one in `H` and at most one whose complement is in `H`
  let Q₀ : Prop := ∃ φ A, Set.BijOn φ X W ∧ A ⊆ X ∧ A.card ≤ 2 ∧ tr X φ A ∈ H
  let Q₁ : Prop := ∃ φ A, Set.BijOn φ X W ∧ A ⊆ X ∧ A.card ≤ 2 ∧ S \ tr X φ A ∈ H
  have finish : ∀ A₀ B₀ A₁ B₁ : Finset T,
      (∀ φ A, Set.BijOn φ X W → A ⊆ X → A.card ≤ 2 → tr X φ A ∈ H → A = A₀ ∧ A.image φ = B₀) →
      (∀ φ A, Set.BijOn φ X W → A ⊆ X → A.card ≤ 2 → S \ tr X φ A ∈ H → A = A₁ ∧ A.image φ = B₁) →
      A₀ ⊆ X → A₁ ⊆ X → A₀.Nonempty → A₁.Nonempty → A₀ ≠ X → A₁ ≠ X →
      (3 ≤ X.card ∨ (A₁ = X \ A₀ ∧ B₁ = W \ B₀ ∧ A₀ = X \ A₁ ∧ B₀ = W \ B₁)) → ∃ φ, Ok S H X φ := by
    intro A₀ B₀ A₁ B₁ hq0 hq1 h0 h1 hn0 hn1 hp0 hp1 h3
    obtain ⟨φ, hφ, h4, h5⟩ := exists_bijOn_avoid (hXc.trans hWc.symm) A₀ B₀ A₁ B₁ h0 h1 hn0 hn1 hp0 hp1 h3
    refine ⟨φ, hφ, fun A hA hAc hbad => ?_⟩
    rcases hbad with h | h
    · obtain ⟨rfl, h6⟩ := hq0 φ A hφ hA hAc h; exact h4 h6
    · obtain ⟨rfl, h6⟩ := hq1 φ A hφ hA hAc h; exact h5 h6
  have cX : ∀ {A : Finset T}, A ⊆ X → A.Nonempty → A ≠ X → (X \ A).Nonempty ∧ X \ A ≠ X := by
    intro A hA hn hp
    constructor
    · rw [Finset.sdiff_nonempty]; exact fun h => hp (hA.antisymm h)
    · intro e; obtain ⟨a, ha⟩ := hn
      have h1 : a ∈ X \ A := by rw [e]; exact hA ha
      exact (Finset.mem_sdiff.1 h1).2 ha
  by_cases hQ₀ : Q₀ <;> by_cases hQ₁ : Q₁
  · obtain ⟨φ₀, A₀, hφ₀, hA₀, hc₀, hb₀⟩ := hQ₀
    obtain ⟨φ₁, A₁, hφ₁, hA₁, hc₁, hb₁⟩ := hQ₁
    obtain ⟨hn0, hp0⟩ := base φ₀ hφ₀ A₀ hA₀ (.inl hb₀)
    obtain ⟨hn1, hp1⟩ := base φ₁ hφ₁ A₁ hA₁ (.inr hb₁)
    refine finish A₀ (A₀.image φ₀) A₁ (A₁.image φ₁)
      (fun φ A h1 h2 h3 h4 => nu h1 hφ₀ h2 hA₀ h3 hc₀ (.inl ⟨h4, hb₀⟩))
      (fun φ A h1 h2 h3 h4 => nu h1 hφ₁ h2 hA₁ h3 hc₁ (.inr ⟨h4, hb₁⟩))
      hA₀ hA₁ hn0 hn1 hp0 hp1 ?_
    by_cases h3 : 3 ≤ X.card
    · exact .inl h3
    · right
      -- for at most four elements the two members of `H` coincide
      have e : tr X φ₀ A₀ = S \ tr X φ₁ A₁ := by
        by_contra hne
        have h4 := hsep _ hb₀ _ hb₁ hne
        have h5 : symmDiff (tr X φ₀ A₀) (S \ tr X φ₁ A₁) ⊆ S := by
          intro x hx
          rcases Finset.mem_symmDiff.1 hx with h | h
          · exact htrS hφ₀ hA₀ h.1
          · exact (Finset.mem_sdiff.1 h.1).1
        have := Finset.card_le_card h5
        omega
      have i0 := himW hφ₀ hA₀
      have i1 := himW hφ₁ hA₁
      have hd : ∀ x ∈ X, x ∉ W := fun x h1 h2 => (Finset.disjoint_left.1 hXW) h1 h2
      have k1 : ∀ x ∈ X, (x ∈ A₀ ↔ x ∉ A₁) := by
        intro x hx
        have e' := Finset.ext_iff.1 e x
        have b0 : x ∉ A₀.image φ₀ := fun h => hd x hx (i0 h)
        have b1 : x ∉ A₁.image φ₁ := fun h => hd x hx (i1 h)
        simp only [tr, Finset.mem_union, Finset.mem_sdiff, hx, hXS hx, b0, b1, true_and, or_false] at e'
        tauto
      have k2 : ∀ x ∈ W, (x ∈ A₀.image φ₀ ↔ x ∉ A₁.image φ₁) := by
        intro x hx
        have e' := Finset.ext_iff.1 e x
        have b0 : x ∉ X := fun h => hd x h hx
        rw [tr, tr, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_sdiff] at e'
        have := hWS hx
        tauto
      have sub : ∀ {A B Y : Finset T}, A ⊆ Y → B ⊆ Y → (∀ x ∈ Y, (x ∈ A ↔ x ∉ B)) →
          B = Y \ A ∧ A = Y \ B := by
        intro A B Y hA hB hk
        constructor <;> ext x <;> rw [Finset.mem_sdiff] <;> constructor
        · intro h; exact ⟨hB h, fun h' => (hk x (hB h)).1 h' h⟩
        · rintro ⟨h, h'⟩; by_contra h2; exact h' ((hk x h).2 h2)
        · intro h; exact ⟨hA h, (hk x (hA h)).1 h⟩
        · rintro ⟨h, h'⟩; exact (hk x h).2 h'
      obtain ⟨r1, r2⟩ := sub hA₀ hA₁ k1
      obtain ⟨r3, r4⟩ := sub i0 i1 k2
      exact ⟨r1, r3, r2, r4⟩
  · obtain ⟨φ₀, A₀, hφ₀, hA₀, hc₀, hb₀⟩ := hQ₀
    obtain ⟨hn0, hp0⟩ := base φ₀ hφ₀ A₀ hA₀ (.inl hb₀)
    obtain ⟨hn1, hp1⟩ := cX hA₀ hn0 hp0
    exact finish A₀ (A₀.image φ₀) (X \ A₀) (W \ A₀.image φ₀)
      (fun φ A h1 h2 h3 h4 => nu h1 hφ₀ h2 hA₀ h3 hc₀ (.inl ⟨h4, hb₀⟩))
      (fun φ A h1 h2 h3 h4 => absurd ⟨φ, A, h1, h2, h3, h4⟩ hQ₁)
      hA₀ Finset.sdiff_subset hn0 hn1 hp0 hp1
      (.inr ⟨rfl, rfl, (Finset.sdiff_sdiff_eq_self hA₀).symm,
        (Finset.sdiff_sdiff_eq_self (himW hφ₀ hA₀)).symm⟩)
  · obtain ⟨φ₀, A₀, hφ₀, hA₀, hc₀, hb₀⟩ := hQ₁
    obtain ⟨hn0, hp0⟩ := base φ₀ hφ₀ A₀ hA₀ (.inr hb₀)
    obtain ⟨hn1, hp1⟩ := cX hA₀ hn0 hp0
    exact finish (X \ A₀) (W \ A₀.image φ₀) A₀ (A₀.image φ₀)
      (fun φ A h1 h2 h3 h4 => absurd ⟨φ, A, h1, h2, h3, h4⟩ hQ₀)
      (fun φ A h1 h2 h3 h4 => nu h1 hφ₀ h2 hA₀ h3 hc₀ (.inr ⟨h4, hb₀⟩))
      Finset.sdiff_subset hA₀ hn1 hn0 hp1 hp0
      (.inr ⟨(Finset.sdiff_sdiff_eq_self hA₀).symm,
        (Finset.sdiff_sdiff_eq_self (himW hφ₀ hA₀)).symm, rfl, rfl⟩)
  · -- there is no bad set near `X`, and every bijection is suitable
    obtain ⟨φ, hφ⟩ := exists_bijOn (hXc.trans hWc.symm)
    refine ⟨φ, hφ, fun A hA hAc hbad => ?_⟩
    rcases hbad with h | h
    · exact hQ₀ ⟨φ, A, hφ, hA, hAc, h⟩
    · exact hQ₁ ⟨φ, A, hφ, hA, hAc, h⟩

private theorem ok_three (hS : S.card = 2 * ρ)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) {X : Finset T}
    (hX : X ∈ goodSplits S ρ H) {φ : T → T}
    (hφ : Ok S H X φ) {a b c : T} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Ok S H X (φ ∘ Equiv.swap a b) ∨ Ok S H X (φ ∘ Equiv.swap a c) ∨
      Ok S H X (φ ∘ Equiv.swap b c) := by
  have nu := @near_unique T _ S ρ H hS hsep X hX
  have himg : ∀ (φ : T → T) (A : Finset T) (a b : T),
      A.image (φ ∘ Equiv.swap a b) = (A.image (Equiv.swap a b)).image φ := by
    intro φ A a b; rw [Finset.image_image]
  have pair : ∀ {φ : T → T} (_ : Ok S H X φ) {a b c : T} (_ : a ∈ X) (_ : b ∈ X) (_ : c ∈ X) (_ : a ≠ b)
      (_ : a ≠ c) (_ : b ≠ c) {A B : Finset T} (_ : A ⊆ X) (_ : B ⊆ X) (_ : A.card ≤ 2) (_ : B.card ≤ 2)
      (_ : (tr X (φ ∘ Equiv.swap a b) A ∈ H ∧ tr X (φ ∘ Equiv.swap a c) B ∈ H) ∨
        (S \ tr X (φ ∘ Equiv.swap a b) A ∈ H ∧ S \ tr X (φ ∘ Equiv.swap a c) B ∈ H)), False := by
    intro φ hφ a b c ha hb hc hab hac hbc A B hA hB hAc hBc h
    obtain ⟨rfl, h1⟩ := nu (bijOn_swap hφ.1 ha hb) (bijOn_swap hφ.1 ha hc) hA hB hAc hBc h
    rw [himg, himg] at h1
    have h2 := image_injOn hφ.1.injOn (image_swap_subset hA ha hb) (image_swap_subset hA ha hc) h1
    have h3 := image_swap_eq (image_swap_ne_swap hab hac hbc h2).1
    have h4 : tr X (φ ∘ Equiv.swap a b) A = tr X φ A := by rw [tr, himg, h3, tr]
    refine hφ.2 A hA hAc ?_
    rw [← h4]
    rcases h with h | h
    · exact .inl h.1
    · exact .inr h.1
  have three : ∀ {φ : T → T} (_ : Ok S H X φ) {a b c : T} (_ : a ∈ X) (_ : b ∈ X) (_ : c ∈ X) (_ : a ≠ b)
      (_ : a ≠ c) (_ : b ≠ c), Ok S H X (φ ∘ Equiv.swap a b) ∨ Ok S H X (φ ∘ Equiv.swap a c) ∨
        Ok S H X (φ ∘ Equiv.swap b c) := by
    intro φ hφ a b c ha hb hc hab hac hbc
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have wit : ∀ {x y : T}, x ∈ X → y ∈ X → ¬ Ok S H X (φ ∘ Equiv.swap x y) →
        ∃ A ⊆ X, A.card ≤ 2 ∧ Bad S H (tr X (φ ∘ Equiv.swap x y) A) := by
      intro x y hx hy h
      by_contra hcon
      push Not at hcon
      exact h ⟨bijOn_swap hφ.1 hx hy, hcon⟩
    obtain ⟨A₁, a1, a2, a3⟩ := wit ha hb h1
    obtain ⟨A₂, b1, b2, b3⟩ := wit ha hc h2
    obtain ⟨A₃, c1, c2, c3⟩ := wit hb hc h3
    have p12 := @pair φ hφ a b c ha hb hc hab hac hbc A₁ A₂ a1 b1 a2 b2
    have p13 := @pair φ hφ b a c hb ha hc hab.symm hbc hac A₁ A₃ a1 c1 a2 c2
    have p23 := @pair φ hφ c a b hc ha hb hac.symm hbc.symm hab A₂ A₃ b1 c1 b2 c2
    rw [Equiv.swap_comm b a] at p13
    rw [Equiv.swap_comm c a, Equiv.swap_comm c b] at p23
    rcases a3 with d1 | d1
    · rcases b3 with d2 | d2
      · exact p12 (.inl ⟨d1, d2⟩)
      · rcases c3 with d3 | d3
        · exact p13 (.inl ⟨d1, d3⟩)
        · exact p23 (.inr ⟨d2, d3⟩)
    · rcases b3 with d2 | d2
      · rcases c3 with d3 | d3
        · exact p23 (.inl ⟨d2, d3⟩)
        · exact p13 (.inr ⟨d1, d3⟩)
      · exact p12 (.inr ⟨d1, d2⟩)
  exact three hφ ha hb hc hab hac hbc

/-- **Separated families give rerouting systems.** If the members of `H` pairwise differ in at least ten
elements, all good splits together form a rerouting system. -/
theorem isRerouting_goodSplits (hS : S.card = 2 * ρ)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card)
    (hne : (goodSplits S ρ H).Nonempty) : IsRerouting S (goodSplits S ρ H) := by
  classical
  have hcompl : ∀ X, X ⊆ S → X.card = ρ → (S \ X).card = ρ := by
    intro X h1 h2; rw [Finset.card_sdiff_of_subset h1]; omega
  refine ⟨hne, fun X hX => hX.1, ?_, ?_⟩
  · rintro X ⟨h1, h2, h3, h4⟩
    exact ⟨Finset.sdiff_subset, hcompl X h1 h2, h4, by rwa [Finset.sdiff_sdiff_eq_self h1]⟩
  intro X hX
  have geo := fun {φ : T → T} (hφ : Set.BijOn φ X (S \ X : Finset T)) => @geom T _ S ρ H hS X hX φ hφ
  -- words along suitable bijections are tame
  have exch_eq : ∀ (φ : T → T) (s : Word T), (∀ x ∈ s, x.2 = φ x.1) →
      exch X s = tr X φ (s.map Prod.fst).toFinset := by
    intro φ s hs
    ext x
    simp only [exch, tr, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_image,
      List.mem_map]
    refine or_congr_right ?_
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.1, ⟨y, hy, rfl⟩, (hs y hy).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, hs y hy⟩
  have good : ∀ φ, Ok S H X φ → ∀ s : Word T, (s.map Prod.fst).Nodup → (∀ x ∈ s, x.1 ∈ X ∧ x.2 = φ x.1) →
      exch X s ∈ goodSplits S ρ H ∨ 3 ≤ s.length := by
    intro φ hφ s hnd hs
    set A := (s.map Prod.fst).toFinset with hA
    have hAX : A ⊆ X := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact (hs y hy).1
    rw [exch_eq φ s fun x hx => (hs x hx).2]
    by_cases hbad : Bad S H (tr X φ A)
    · right
      have h1 : A.card = s.length := by rw [hA, List.toFinset_card_of_nodup hnd, List.length_map]
      by_contra hcon
      exact hφ.2 A hAX (by omega) hbad
    · simp only [Bad, not_or] at hbad
      exact .inl ⟨(geo hφ.1 hAX).2.1, (geo hφ.1 hAX).2.2, hbad.1, hbad.2⟩
  have tame := fun s φ => tame_of_three (Ok S H X) (fun φ hφ a b c => ok_three hS hsep hX hφ) good s.length s φ rfl
  obtain ⟨φ, hφ⟩ := exists_ok hS hsep hX
  let G : Word T → Prop := fun s => (s.map Prod.fst).Nodup ∧ ∀ x ∈ s, x.1 ∈ X ∧ x.2 = φ x.1
  refine extendable_of_strategy G (fun s hs => tame s φ hφ hs.1 hs.2) ?_ ?_ [] ⟨by simp, by simp⟩
  · intro s hs
    refine ⟨hs.1, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hs.2 x hx).1
  · intro s hs p hp hps
    refine ⟨φ p, Finset.mem_coe.1 (hφ.1.mapsTo (Finset.mem_coe.2 hp)), ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      obtain ⟨h1, h2⟩ := hs.2 x hx
      rw [h2] at e
      exact hps (hφ.1.injOn (Finset.mem_coe.2 h1) (Finset.mem_coe.2 hp) e ▸ List.mem_map_of_mem hx)
    · rw [List.map_append, List.nodup_append]
      refine ⟨hs.1, by simp, ?_⟩
      rintro a ha b hb rfl
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; exact hps ha
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hs.2 x hx
      · exact ⟨hp, rfl⟩

end separated

/-- `M` is the sparse paving matroid of rank `r` on the whole type `T` whose circuit-hyperplanes are the
members of `H`: the bases are all `r`-sets outside `H`. -/
def IsSparsePaving {T : Type} (M : Matroid T) (r : ℕ) (H : Set (Finset T)) : Prop :=
  ∀ B : Finset T, M.IsBase (B : Set T) ↔ B.card = r ∧ B ∉ H

theorem IsSparsePaving.reroutable {T : Type} [DecidableEq T] {M : Matroid T} {r : ℕ}
    {H : Set (Finset T)} (hM : IsSparsePaving M r H)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) : Reroutable M := by
  intro B B' hB hB'
  obtain ⟨h1, h2⟩ := (hM B).1 hB
  obtain ⟨h3, h4⟩ := (hM B').1 hB'
  set Z := B ∩ B' with hZ
  set S := symmDiff B B' with hS
  let H' : Set (Finset T) := {C | C ⊆ S ∧ Z ∪ C ∈ H}
  have hdis : Disjoint Z S := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hZ, hS, Finset.mem_inter, Finset.mem_symmDiff] at hx hx'; tauto
  have e1 : B \ B' ∪ B' \ B = S := by ext x; simp [hS, Finset.mem_symmDiff]
  have c1 : (B \ B').card + Z.card = r := by rw [← h1]; exact Finset.card_sdiff_add_card_inter B B'
  have c2 : (B' \ B).card + Z.card = r := by
    rw [← h3, hZ, Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B' B
  have c3 : S.card = 2 * (B \ B').card := by
    rw [← e1, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
  have hsub : goodSplits S (B \ B').card H' = splits M B B' := by
    ext X
    simp only [goodSplits, splits, Set.mem_ofPred_eq, ← hZ, ← hS]
    rw [hM, hM]
    constructor
    · rintro ⟨a1, a2, a3, a4⟩
      have d1 : Disjoint Z X := Finset.disjoint_of_subset_right a1 hdis
      have d2 : Disjoint Z (S \ X) := Finset.disjoint_of_subset_right Finset.sdiff_subset hdis
      refine ⟨a1, ⟨?_, fun h => a3 ⟨a1, h⟩⟩, ⟨?_, fun h => a4 ⟨Finset.sdiff_subset, h⟩⟩⟩
      · rw [Finset.card_union_of_disjoint d1]; omega
      · rw [Finset.card_union_of_disjoint d2, Finset.card_sdiff_of_subset a1]; omega
    · rintro ⟨a1, ⟨a2, a3⟩, ⟨a4, a5⟩⟩
      have d1 : Disjoint Z X := Finset.disjoint_of_subset_right a1 hdis
      rw [Finset.card_union_of_disjoint d1] at a2
      exact ⟨a1, by omega, fun h => a3 h.2, fun h => a5 h.2⟩
  refine ⟨_, hsub.subset, isRerouting_goodSplits c3 ?_ ?_⟩
  · rintro Y ⟨hY, hY'⟩ Y₁ ⟨hY₁, hY₁'⟩ hne
    have e2 : symmDiff (Z ∪ Y) (Z ∪ Y₁) = symmDiff Y Y₁ := by
      ext x
      have b1 := @hY x
      have b2 := @hY₁ x
      have b3 : x ∈ Z → x ∉ S := fun h => (Finset.disjoint_left.1 hdis) h
      simp only [Finset.mem_symmDiff, Finset.mem_union]; tauto
    rw [← e2]
    refine hsep _ hY' _ hY₁' fun e => hne ?_
    ext x
    have b1 := @hY x
    have b2 := @hY₁ x
    have b3 : x ∈ Z → x ∉ S := fun h => (Finset.disjoint_left.1 hdis) h
    have b4 := Finset.ext_iff.1 e x
    simp only [Finset.mem_union] at b4; tauto
  · refine ⟨B \ B', ?_⟩
    rw [hsub]
    refine ⟨by rw [← hS, ← e1]; exact Finset.subset_union_left, ?_, ?_⟩
    · have : B ∩ B' ∪ B \ B' = B := by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [this]; exact hB
    · have : B ∩ B' ∪ (symmDiff B B' \ (B \ B')) = B' := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]; tauto
      rw [this]; exact hB'

/-- **Theorem 9.** A sparse paving matroid whose circuit-hyperplanes pairwise differ in at least ten
elements has the Kőnig property. -/
theorem IsSparsePaving.konig {T : Type} [Finite T] [DecidableEq T] {M : Matroid T} {r : ℕ}
    {H : Set (Finset T)} (hM : IsSparsePaving M r H)
    (hsep : ∀ Y ∈ H, ∀ Y' ∈ H, Y ≠ Y' → 10 ≤ (symmDiff Y Y').card) : Konig M :=
  (hM.reroutable hsep).konig

end Trailcore
