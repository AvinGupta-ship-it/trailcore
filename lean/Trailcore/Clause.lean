import Trailcore.Criteria

/-!
# Families of valid splits that express "not all equal"

Let `R` be a nonempty family of `r`-subsets of a finite set `S` that is closed under complements, and suppose
that for all `X ∈ R` and `p ∈ X` some set `(X \ {p}) ∪ {q}` with `q ∉ X` is in `R`. The valid splits of a block minor
have these properties. Either `R` contains all transversals of a pairing of `S`, or the condition that three
variables are not all equal can be expressed by one constraint with the relation `R`, in which variables may be
repeated and negated, elements may be left unconstrained and one auxiliary variable may occur
(`IsSplitFamily.exists_clause`). This is used in the proof of Theorem 11.
-/

namespace Trailcore

open Finset

variable {P : Type} [DecidableEq P] {S : Finset P} {R : Set (Finset P)} {r : ℕ}

/-- Nonempty families of `r`-sets that are closed under complements and allow an exchange at every element. -/
structure IsSplitFamily (S : Finset P) (R : Set (Finset P)) (r : ℕ) : Prop where
  nonempty : R.Nonempty
  subset : ∀ X ∈ R, X ⊆ S
  card : ∀ X ∈ R, #X = r
  compl : ∀ X ∈ R, S \ X ∈ R
  exchange : ∀ X ∈ R, ∀ p ∈ X, ∃ q ∈ S \ X, Arrow R X p q

/-- The values of four variables, the last of which is the auxiliary variable. -/
def lits (f : Fin 3 → Bool) (g : Bool) : Fin 4 → Bool := ![f 0, f 1, f 2, g]

/-- The variables satisfy the constraint in which the element `p` carries the literal `κ p`, if there is one. -/
def Sat3 (S : Finset P) (R : Set (Finset P)) (κ : P → Option (Fin 4 × Bool)) (f : Fin 3 → Bool) (g : Bool) : Prop :=
  ∃ X ∈ R, ∀ p ∈ S, ∀ j σ, κ p = some (j, σ) → (p ∈ X ↔ lits f g j = σ)

/-- The constraint given by `κ` is satisfiable if and only if the three variables are not all equal. -/
def IsClause (S : Finset P) (R : Set (Finset P)) (κ : P → Option (Fin 4 × Bool)) : Prop :=
  ∀ f : Fin 3 → Bool, (∃ g, Sat3 S R κ f g) ↔ ¬ (f 0 = f 1 ∧ f 1 = f 2)

theorem lits_not (f : Fin 3 → Bool) (g : Bool) (j : Fin 4) : lits (fun i => !f i) (!g) j = !lits f g j := by
  fin_cases j <;> rfl

theorem IsSplitFamily.sat_not (hR : IsSplitFamily S R r) {κ : P → Option (Fin 4 × Bool)} {f : Fin 3 → Bool} {g : Bool}
    (h : Sat3 S R κ f g) : Sat3 S R κ (fun i => !f i) (!g) := by
  obtain ⟨X, hX, h⟩ := h
  refine ⟨S \ X, hR.compl X hX, fun p hp j σ hj => ?_⟩
  rw [mem_sdiff, lits_not, h p hp j σ hj]
  cases lits f g j <;> cases σ <;> simp [hp]

/-- It suffices to treat the assignments with a given value of one more bit. -/
theorem IsSplitFamily.isClause (hR : IsSplitFamily S R r) {κ : P → Option (Fin 4 × Bool)}
    (h1 : ∀ g, ¬ Sat3 S R κ (fun _ => true) g)
    (h2 : ∀ f : Fin 3 → Bool, ¬ (f 0 = f 1 ∧ f 1 = f 2) → ∃ g, Sat3 S R κ f g ∨ Sat3 S R κ (fun i => !f i) g) :
    IsClause S R κ := by
  intro f
  constructor
  · rintro ⟨g, h⟩ ⟨h3, h4⟩
    have h5 : ∀ i, f i = f 0 := by intro i; fin_cases i; exacts [rfl, h3.symm, (h3.trans h4).symm]
    cases h0 : f 0
    · apply h1 (!g)
      have := hR.sat_not h
      rwa [show (fun i => !f i) = fun _ => true from funext fun i => by rw [h5, h0]; rfl] at this
    · apply h1 g
      rwa [show f = fun _ => true from funext fun i => by rw [h5, h0]] at h
  · intro h
    obtain ⟨g, h | h⟩ := h2 f h
    · exact ⟨g, h⟩
    · have := hR.sat_not h
      simp only [Bool.not_not] at this
      exact ⟨_, this⟩

theorem mem_exchange {X : Finset P} {p q t : P} : t ∈ insert q (X.erase p) ↔ t = q ∨ (t ≠ p ∧ t ∈ X) := by
  rw [mem_insert, mem_erase]

/-- Two different elements of a member can be exchanged for the same element. -/
theorem IsSplitFamily.clause_of_shared (hR : IsSplitFamily S R r) {X : Finset P} (hX : X ∈ R) {p₁ p₂ q : P}
    (hp₁ : p₁ ∈ X) (hp₂ : p₂ ∈ X) (hne : p₁ ≠ p₂) (hq : q ∈ S \ X) (h₁ : Arrow R X p₁ q) (h₂ : Arrow R X p₂ q) :
    ∃ κ, IsClause S R κ := by
  obtain ⟨hqS, hqX⟩ := mem_sdiff.1 hq
  have hq₁ : q ≠ p₁ := fun h => hqX (h ▸ hp₁)
  have hq₂ : q ≠ p₂ := fun h => hqX (h ▸ hp₂)
  let κ : P → Option (Fin 4 × Bool) := fun s => if s = p₁ then some (0, true) else if s = p₂ then some (1, true) else
    if s = q then some (2, true) else some (3, decide (s ∈ X))
  have k₁ : κ p₁ = some (0, true) := by simp [κ]
  have k₂ : κ p₂ = some (1, true) := by simp [κ, hne.symm]
  have k₃ : κ q = some (2, true) := by simp [κ, hq₁, hq₂]
  have k₄ : ∀ s, s ≠ p₁ → s ≠ p₂ → s ≠ q → κ s = some (3, decide (s ∈ X)) := fun s h h' h'' => by simp [κ, h, h', h'']
  -- the constraint for a set with the auxiliary variable equal to `true`
  have key : ∀ Y ∈ R, (∀ s ∈ S, s ≠ p₁ → s ≠ p₂ → s ≠ q → (s ∈ Y ↔ s ∈ X)) → ∀ f : Fin 3 → Bool,
      (p₁ ∈ Y ↔ f 0 = true) → (p₂ ∈ Y ↔ f 1 = true) → (q ∈ Y ↔ f 2 = true) → Sat3 S R κ f true := by
    intro Y hY h f h0 h1 h2
    refine ⟨Y, hY, fun s hs j σ hj => ?_⟩
    by_cases e1 : s = p₁
    · subst e1; rw [k₁] at hj; cases hj; exact h0
    by_cases e2 : s = p₂
    · subst e2; rw [k₂] at hj; cases hj; exact h1
    by_cases e3 : s = q
    · subst e3; rw [k₃] at hj; cases hj; exact h2
    rw [k₄ s e1 e2 e3] at hj; cases hj
    rw [h s hs e1 e2 e3]
    change _ ↔ true = decide (s ∈ X)
    rw [eq_comm, decide_eq_true_eq]
  refine ⟨κ, hR.isClause ?_ ?_⟩
  · rintro g ⟨Y, hY, h⟩
    have e1 : p₁ ∈ Y := (h p₁ (hR.subset X hX hp₁) _ _ k₁).2 rfl
    have e2 : p₂ ∈ Y := (h p₂ (hR.subset X hX hp₂) _ _ k₂).2 rfl
    have e3 : q ∈ Y := (h q hqS _ _ k₃).2 rfl
    have e4 : ∀ s ∈ S, s ≠ p₁ → s ≠ p₂ → s ≠ q → (s ∈ Y ↔ g = decide (s ∈ X)) := fun s hs h1 h2 h3 =>
      h s hs _ _ (k₄ s h1 h2 h3)
    cases g
    · -- then `Y` contains the complement of `X` and two more elements
      have hsub : insert p₁ (insert p₂ (S \ X)) ⊆ Y := by
        intro s hs
        rw [mem_insert, mem_insert, mem_sdiff] at hs
        rcases hs with rfl | rfl | ⟨hs, hsX⟩
        · exact e1
        · exact e2
        · by_cases h3 : s = q
          · exact h3 ▸ e3
          · exact (e4 s hs (fun h => hsX (h ▸ hp₁)) (fun h => hsX (h ▸ hp₂)) h3).2 (by simp [hsX])
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne, hp₁]), card_insert_of_notMem (by simp [hp₂]), hR.card _ (hR.compl X hX),
        hR.card Y hY] at h1
      omega
    · have hsub : insert q X ⊆ Y := by
        intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact e3
        · by_cases h1 : s = p₁
          · exact h1 ▸ e1
          by_cases h2 : s = p₂
          · exact h2 ▸ e2
          exact (e4 s (hR.subset X hX hs) h1 h2 fun h => hqX (h ▸ hs)).2 (by simp [hs])
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem hqX, hR.card X hX, hR.card Y hY] at h1
      omega
  · -- the three sets `X`, `X - p₁ + q` and `X - p₂ + q`
    intro f hf
    have s1 : ∀ f : Fin 3 → Bool, f 0 = true → f 1 = true → f 2 = false → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key X hX (fun _ _ _ _ _ => Iff.rfl) f (by simp [h0, hp₁]) (by simp [h1, hp₂]) (by simp [h2, hqX])
    have s2 : ∀ f : Fin 3 → Bool, f 0 = false → f 1 = true → f 2 = true → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key _ h₁ (fun s _ h3 _ h5 => by rw [mem_exchange]; tauto) f (by rw [mem_exchange, h0]; simp [hq₁.symm])
        (by rw [mem_exchange, h1]; simp [hne.symm, hp₂]) (by rw [mem_exchange, h2]; simp)
    have s3 : ∀ f : Fin 3 → Bool, f 0 = true → f 1 = false → f 2 = true → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key _ h₂ (fun s _ _ h4 h5 => by rw [mem_exchange]; tauto) f (by rw [mem_exchange, h0]; simp [hne, hp₁])
        (by rw [mem_exchange, h1]; simp [hq₂.symm]) (by rw [mem_exchange, h2]; simp)
    refine ⟨true, ?_⟩
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hf
    · exact .inr (s1 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact .inr (s3 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact .inl (s2 _ h0 h1 h2)
    · exact .inr (s2 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact .inl (s3 _ h0 h1 h2)
    · exact .inl (s1 _ h0 h1 h2)
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hf

/-- The exchanges at a member are unique, but one of them is lost after another exchange. -/
theorem IsSplitFamily.clause_of_lost (hR : IsSplitFamily S R r)
    (huniq : ∀ X ∈ R, ∀ p ∈ X, ∀ p' ∈ X, ∀ q ∈ S \ X, Arrow R X p q → Arrow R X p' q → p = p')
    {X : Finset P} (hX : X ∈ R) {p₁ p₂ q₁ q₂ : P} (hp₁ : p₁ ∈ X) (hp₂ : p₂ ∈ X) (hne : p₁ ≠ p₂) (hq₁ : q₁ ∈ S \ X)
    (hq₂ : q₂ ∈ S \ X) (h₁ : Arrow R X p₁ q₁) (h₂ : Arrow R X p₂ q₂)
    (hlost : ¬ Arrow R (insert q₁ (X.erase p₁)) p₂ q₂) : ∃ κ, IsClause S R κ := by
  have hXS := hR.subset X hX
  obtain ⟨hq₁S, hq₁X⟩ := mem_sdiff.1 hq₁
  obtain ⟨hq₂S, hq₂X⟩ := mem_sdiff.1 hq₂
  have nq : ∀ {p q : P}, p ∈ X → q ∉ X → p ≠ q := fun hp hq h => hq (h ▸ hp)
  -- uniqueness for the complement
  have huniq' : ∀ p ∈ X, ∀ q ∈ S \ X, ∀ q' ∈ S \ X, Arrow R X p q → Arrow R X p q' → q = q' := by
    intro p hp q hq q' hq' h h'
    have conv : ∀ q ∈ S \ X, Arrow R X p q → Arrow R (S \ X) q p := by
      intro q hq h
      have := hR.compl _ h
      unfold Arrow
      convert this using 1
      ext t
      simp only [mem_insert, mem_erase, mem_sdiff] at hq ⊢
      by_cases e1 : t = p
      · subst e1; simp [hXS hp, nq hp hq.2]
      · by_cases e2 : t = q
        · subst e2; simp [e1]
        · simp [e1, e2]
    refine huniq _ (hR.compl X hX) q hq q' hq' p ?_ (conv q hq h) (conv q' hq' h')
    simp [hXS hp, hp]
  set Z := insert q₁ (X.erase p₁) with hZ
  have hp₂Z : p₂ ∈ Z := by simp [Z, hne.symm, hp₂]
  obtain ⟨q₃, hq₃, h₃⟩ := hR.exchange Z h₁ p₂ hp₂Z
  obtain ⟨hq₃S, hq₃Z⟩ := mem_sdiff.1 hq₃
  have h32 : q₃ ≠ q₂ := fun h => hlost (h ▸ h₃)
  have h31 : q₃ ≠ q₁ := fun h => hq₃Z (by simp [Z, h])
  have hq₁₂ : q₁ ≠ q₂ := fun h => hne (huniq X hX p₁ hp₁ p₂ hp₂ q₁ hq₁ h₁ (h ▸ h₂))
  have h3p : q₃ ≠ p₁ := by
    rintro rfl
    refine hne (huniq X hX q₃ hp₁ p₂ hp₂ q₁ hq₁ h₁ ?_)
    unfold Arrow at h₃ ⊢
    convert h₃ using 1
    ext t
    simp only [Z, mem_insert, mem_erase]
    by_cases e1 : t = q₃
    · subst e1; simp [hne, hp₁]
    · by_cases e2 : t = q₁
      · subst e2; simp [(nq hp₂ hq₁X).symm]
      · simp [e1, e2]
  have hq₃X : q₃ ∉ X := fun h => hq₃Z (by simp [Z, h, h3p])
  let κ : P → Option (Fin 4 × Bool) := fun s => if s = p₁ then some (0, true) else if s = q₃ then some (1, true) else
    if s = p₂ ∨ s = q₁ ∨ s = q₂ then none else some (2, decide (s ∈ X))
  have k₁ : κ p₁ = some (0, true) := by simp [κ]
  have k₂ : κ q₃ = some (1, true) := by simp [κ, h3p]
  have k₃ : ∀ s, s ≠ p₁ → s ≠ q₃ → s ≠ p₂ → s ≠ q₁ → s ≠ q₂ → κ s = some (2, decide (s ∈ X)) :=
    fun s h1 h2 h3 h4 h5 => by simp [κ, h1, h2, h3, h4, h5]
  have key : ∀ Y ∈ R, (∀ s ∈ S, s ≠ p₁ → s ≠ q₃ → s ≠ p₂ → s ≠ q₁ → s ≠ q₂ → (s ∈ Y ↔ s ∈ X)) → ∀ f : Fin 3 → Bool,
      (p₁ ∈ Y ↔ f 0 = true) → (q₃ ∈ Y ↔ f 1 = true) → f 2 = true → Sat3 S R κ f true := by
    intro Y hY h f h0 h1 h2
    refine ⟨Y, hY, fun s hs j σ hj => ?_⟩
    by_cases e1 : s = p₁
    · subst e1; rw [k₁] at hj; cases hj; exact h0
    by_cases e2 : s = q₃
    · subst e2; rw [k₂] at hj; cases hj; exact h1
    by_cases e3 : s = p₂ ∨ s = q₁ ∨ s = q₂
    · simp [κ, e1, e2, e3] at hj
    · rw [not_or, not_or] at e3
      rw [k₃ s e1 e2 e3.1 e3.2.1 e3.2.2] at hj; cases hj
      rw [h s hs e1 e2 e3.1 e3.2.1 e3.2.2]
      change _ ↔ f 2 = decide (s ∈ X)
      rw [h2, eq_comm, decide_eq_true_eq]
  refine ⟨κ, hR.isClause ?_ ?_⟩
  · rintro g ⟨Y, hY, h⟩
    have e1 : p₁ ∈ Y := (h p₁ (hXS hp₁) _ _ k₁).2 rfl
    have e2 : q₃ ∈ Y := (h q₃ hq₃S _ _ k₂).2 rfl
    have hsub : insert q₃ (X.erase p₂) ⊆ Y := by
      intro s hs
      rcases mem_insert.1 hs with rfl | hs
      · exact e2
      · obtain ⟨h1, h2⟩ := mem_erase.1 hs
        by_cases h3 : s = p₁
        · exact h3 ▸ e1
        exact (h s (hXS h2) _ _ (k₃ s h3 (nq h2 hq₃X) h1 (nq h2 hq₁X) (nq h2 hq₂X))).2 (by simp [h2]; rfl)
    have h1 : insert q₃ (X.erase p₂) = Y := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [card_insert_of_notMem (fun h => hq₃X (mem_erase.1 h).2), card_erase_of_mem hp₂, hR.card X hX, hR.card Y hY]
      omega
    have h2 : Arrow R X p₂ q₃ := by unfold Arrow; rw [h1]; exact hY
    exact h32 (huniq' p₂ hp₂ q₃ (mem_sdiff.2 ⟨hq₃S, hq₃X⟩) q₂ hq₂ h2 h₂)
  · intro f hf
    have s1 : ∀ f : Fin 3 → Bool, f 0 = true → f 1 = false → f 2 = true → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key X hX (fun _ _ _ _ _ _ _ => Iff.rfl) f (by simp [h0, hp₁]) (by simp [h1, hq₃X]) h2
    have s2 : ∀ f : Fin 3 → Bool, f 0 = false → f 1 = false → f 2 = true → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key _ h₁ (fun s _ h3 _ _ h6 _ => by rw [mem_exchange]; tauto) f (by rw [mem_exchange, h0]; simp [nq hp₁ hq₁X])
        (by rw [mem_exchange, h1]; simp [h31, hq₃X]) h2
    have s3 : ∀ f : Fin 3 → Bool, f 0 = false → f 1 = true → f 2 = true → Sat3 S R κ f true := fun f h0 h1 h2 =>
      key _ h₃ (fun s _ h3 h4 h5 h6 _ => by rw [mem_exchange, hZ, mem_exchange]; tauto) f
        (by rw [mem_exchange, hZ, mem_exchange, h0]; simp [h3p.symm, nq hp₁ hq₁X])
        (by rw [mem_exchange, h1]; simp) h2
    refine ⟨true, ?_⟩
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hf
    · exact .inl (s2 _ h0 h1 h2)
    · exact .inr (s1 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact .inl (s3 _ h0 h1 h2)
    · exact .inr (s3 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact .inl (s1 _ h0 h1 h2)
    · exact .inr (s2 _ (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact absurd ⟨h0.trans h1.symm, h1.trans h2.symm⟩ hf

/-- Either the family contains all transversals of a pairing, or it expresses "not all equal". -/
theorem IsSplitFamily.exists_clause (hR : IsSplitFamily S R r) :
    (∃ σ, UniversallyValid S R σ) ∨ ∃ κ, IsClause S R κ := by
  by_cases hA : ∀ X ∈ R, ∀ p ∈ X, ∀ p' ∈ X, ∀ q ∈ S \ X, Arrow R X p q → Arrow R X p' q → p = p'
  swap
  · push Not at hA
    obtain ⟨X, hX, p, hp, p', hp', q, hq, h, h', hne⟩ := hA
    exact .inr (hR.clause_of_shared hX hp hp' hne hq h h')
  by_cases hB : ∀ X ∈ R, ∀ p₁ ∈ X, ∀ p₂ ∈ X, p₁ ≠ p₂ → ∀ q₁ ∈ S \ X, ∀ q₂ ∈ S \ X, Arrow R X p₁ q₁ → Arrow R X p₂ q₂ →
      Arrow R (insert q₁ (X.erase p₁)) p₂ q₂
  swap
  · push Not at hB
    obtain ⟨X, hX, p₁, hp₁, p₂, hp₂, hne, q₁, hq₁, q₂, hq₂, h₁, h₂, h⟩ := hB
    exact .inr (hR.clause_of_lost hA hX hp₁ hp₂ hne hq₁ hq₂ h₁ h₂ h)
  left
  obtain ⟨X₀, hX₀⟩ := hR.nonempty
  have hXS := hR.subset X₀ hX₀
  choose! φ hφ1 hφ2 using hR.exchange X₀ hX₀
  have hinj : Set.InjOn φ X₀ := fun p hp p' hp' h =>
    hA X₀ hX₀ p hp p' hp' (φ p) (hφ1 p hp) (hφ2 p hp) (h ▸ hφ2 p' hp')
  have himg : X₀.image φ = S \ X₀ := by
    refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq; exact hφ1 p hp
    · rw [card_image_of_injOn hinj, hR.card _ hX₀, hR.card _ (hR.compl _ hX₀)]
  have hsurj : ∀ q ∈ S \ X₀, ∃ p ∈ X₀, φ p = q := fun q hq => mem_image.1 (himg ▸ hq)
  choose! ψ hψ1 hψ2 using hsurj
  have hψφ : ∀ p ∈ X₀, ψ (φ p) = p := fun p hp => hinj (hψ1 _ (hφ1 p hp)) hp (hψ2 _ (hφ1 p hp))
  let σ : P → P := fun p => if p ∈ X₀ then φ p else ψ p
  have σ1 : ∀ p ∈ X₀, σ p = φ p := fun p hp => by simp [σ, hp]
  have σ2 : ∀ p ∈ S \ X₀, σ p = ψ p := fun p hp => by simp [σ, (mem_sdiff.1 hp).2]
  have hσS : ∀ p ∈ S, σ p ∈ S := by
    intro p hp
    by_cases h : p ∈ X₀
    · rw [σ1 p h]; exact (mem_sdiff.1 (hφ1 p h)).1
    · rw [σ2 p (mem_sdiff.2 ⟨hp, h⟩)]; exact hXS (hψ1 p (mem_sdiff.2 ⟨hp, h⟩))
  have hσσ : ∀ p ∈ S, σ (σ p) = p := by
    intro p hp
    by_cases h : p ∈ X₀
    · rw [σ1 p h, σ2 _ (hφ1 p h), hψφ p h]
    · have h' := mem_sdiff.2 ⟨hp, h⟩
      rw [σ2 p h', σ1 _ (hψ1 p h'), hψ2 p h']
  have hσX : ∀ p ∈ S, (p ∈ X₀ ↔ σ p ∉ X₀) := by
    intro p hp
    by_cases h : p ∈ X₀
    · simp only [h, true_iff]; rw [σ1 p h]; exact (mem_sdiff.1 (hφ1 p h)).2
    · simp only [h, false_iff, not_not]; rw [σ2 p (mem_sdiff.2 ⟨hp, h⟩)]; exact hψ1 p (mem_sdiff.2 ⟨hp, h⟩)
  have hσne : ∀ p ∈ S, σ p ≠ p := fun p hp h => by have := hσX p hp; rw [h] at this; tauto
  refine ⟨σ, hσS, hσσ, hσne, ?_⟩
  -- all transversals are reached by exchanges
  have main : ∀ n, ∀ Y ⊆ S, (∀ p ∈ S, (p ∈ Y ↔ σ p ∉ Y)) → #(X₀ \ Y) = n → Y ∈ R ∧ ∀ p ∈ Y, Arrow R Y p (σ p) := by
    intro n
    induction n with
    | zero =>
      intro Y hY hYσ hn
      have h1 : X₀ ⊆ Y := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hn)
      have h2 : Y = X₀ := by
        refine (Subset.antisymm h1 fun p hp => ?_).symm
        by_contra h
        have h3 : σ p ∈ X₀ := by have := hσX p (hY hp); tauto
        exact (hYσ p (hY hp)).1 hp (h1 h3)
      subst h2
      exact ⟨hX₀, fun p hp => by rw [σ1 p hp]; exact hφ2 p hp⟩
    | succ n ih =>
      intro Y hY hYσ hn
      obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #(X₀ \ Y))
      obtain ⟨ha1, ha2⟩ := mem_sdiff.1 ha
      have haS := hXS ha1
      have hσa : σ a ∈ Y := by have := hYσ a haS; tauto
      -- exchange `σ a` for `a`
      let W := insert a (Y.erase (σ a))
      have hWm : ∀ t, t ∈ W ↔ t = a ∨ (t ≠ σ a ∧ t ∈ Y) := fun t => mem_exchange
      have hWS : W ⊆ S := insert_subset haS ((erase_subset _ _).trans hY)
      have hWσ : ∀ p ∈ S, (p ∈ W ↔ σ p ∉ W) := by
        intro p hp
        rw [hWm, hWm]
        have h1 := hYσ p hp
        have h2 : σ p = a ↔ p = σ a := ⟨fun h => by rw [← h, hσσ p hp], fun h => by rw [h, hσσ a haS]⟩
        have h3 : σ p = σ a ↔ p = a := ⟨fun h => by rw [← hσσ p hp, h, hσσ a haS], fun h => by rw [h]⟩
        have h4 := hσne a haS
        rw [h2, ne_eq (σ p), h3]
        by_cases e1 : p = a
        · subst e1; simp [h4.symm]
        · by_cases e2 : p = σ a
          · simp [e2, h4]
          · simp [e1, e2, h1]
      have hcard : #(X₀ \ W) = n := by
        have : X₀ \ W = (X₀ \ Y).erase a := by
          ext t
          rw [mem_sdiff, hWm, mem_erase, mem_sdiff]
          by_cases e1 : t = a
          · simp [e1]
          · have : t ∈ X₀ → t ≠ σ a := fun h h' => by
              have := (hσX a haS).1 ha1; rw [← h'] at this; exact this h
            simp only [e1, false_or]; tauto
        rw [this, card_erase_of_mem ha, hn]; rfl
      obtain ⟨hWR, hWa⟩ := ih W hWS hWσ hcard
      have haW : a ∈ W := by simp [W]
      have hYW : insert (σ a) (W.erase a) = Y := by
        ext t
        rw [mem_exchange, hWm]
        by_cases e1 : t = a
        · subst e1; simp [(hσne t haS).symm, ha2]
        · by_cases e2 : t = σ a
          · subst e2; simp [hσa]
          · simp [e1, e2]
      have hYR : Y ∈ R := by have := hWa a haW; unfold Arrow at this; rwa [hYW] at this
      refine ⟨hYR, fun p hp => ?_⟩
      by_cases e1 : p = σ a
      · subst e1
        rw [hσσ a haS]; exact hWR
      · have hpa : p ≠ a := fun h => ha2 (h ▸ hp)
        have hpW : p ∈ W := (hWm p).2 (.inr ⟨e1, hp⟩)
        have h1 := hB W hWR a haW p hpW hpa.symm (σ a) (mem_sdiff.2 ⟨hσS a haS, (hWσ a haS).1 haW⟩) (σ p)
          (mem_sdiff.2 ⟨hσS p (hY hp), (hWσ p (hY hp)).1 hpW⟩) (hWa a haW) (hWa p hpW)
        rwa [hYW] at h1
  exact fun Y hY hYσ => (main _ Y hY hYσ rfl).1

end Trailcore
