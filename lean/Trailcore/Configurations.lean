import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Reducible configurations

Proposition 14.2. A gluing consists of nodes with ports, a relation at every node, and links that join ports in
pairs; in a proper colouring the colours at every node belong to its relation and linked ports have different colours. A
configuration is a set of nodes together with some of the links between them. It is reducible if its free ports can be
paired such that every colouring of the free ports in which paired ports have different colours extends to the
configuration. If a gluing without proper colouring contains a reducible configuration, the remaining nodes have a gluing
without proper colouring (`exists_smaller_gluing`). So a gluing without proper colouring that has the fewest nodes
contains no reducible configuration.

A set of links is described by an involution that fixes the ports without link.
-/

namespace Trailcore

open Finset

variable {X : Type} [DecidableEq X]

/-- The colouring gives different colours to linked ports. -/
def Respects (l : X → X) (c : X → Bool) : Prop := ∀ x, l x ≠ x → c x ≠ c (l x)

/-- Two ports `p` and `q` that must have different colours are removed, and their partners are linked. -/
def contractPair (l : X → X) (p q x : X) : X :=
  if x = p ∨ x = q then x else
    if l x = p then (if l q = q ∨ l q = p then x else l q) else
      if l x = q then (if l p = p ∨ l p = q then x else l p) else l x

theorem contractPair_involutive {l : X → X} (hl : ∀ x, l (l x) = x) {p q : X} (hpq : p ≠ q) (x : X) :
    contractPair l p q (contractPair l p q x) = x := by
  have h1 : ∀ x y, l x = y ↔ x = l y := fun x y => ⟨fun h => by rw [← h, hl], fun h => by rw [h, hl]⟩
  unfold contractPair
  by_cases e1 : x = p ∨ x = q
  · simp [e1]
  rw [ite_eq_right e1]
  rw [not_or] at e1
  by_cases e2 : l x = p
  · rw [ite_eq_left e2]
    have e3 : x = l p := (h1 _ _).1 e2
    by_cases e4 : l q = q ∨ l q = p
    · rw [ite_eq_left e4, ite_eq_right (by tauto), ite_eq_left e2, ite_eq_left e4]
    · rw [ite_eq_right e4]
      rw [not_or] at e4
      have e5 : l p ≠ p := fun h => e1.1 (e3.trans h)
      have e6 : l p ≠ q := fun h => e1.2 (e3.trans h)
      rw [ite_eq_right (by tauto), hl, ite_eq_right hpq.symm, ite_eq_left rfl, ite_eq_right (by tauto)]
      exact e3.symm
  · rw [ite_eq_right e2]
    by_cases e3 : l x = q
    · rw [ite_eq_left e3]
      have e4 : x = l q := (h1 _ _).1 e3
      by_cases e5 : l p = p ∨ l p = q
      · rw [ite_eq_left e5, ite_eq_right (by tauto), ite_eq_right e2, ite_eq_left e3, ite_eq_left e5]
      · rw [ite_eq_right e5]
        rw [not_or] at e5
        have e6 : l q ≠ q := fun h => e1.2 (e4.trans h)
        have e7 : l q ≠ p := fun h => e1.1 (e4.trans h)
        rw [ite_eq_right (by tauto), hl, ite_eq_left rfl, ite_eq_right (by tauto)]
        exact e4.symm
    · rw [ite_eq_right e3, ite_eq_right (by tauto), hl, ite_eq_right e1.1, ite_eq_right e1.2]

/-- A colouring that respects the links after the removal of `p` and `q` extends to `p` and `q`. -/
theorem contractPair_extend {l : X → X} (hl : ∀ x, l (l x) = x) {p q : X} (hpq : p ≠ q) {c : X → Bool}
    (hc : Respects (contractPair l p q) c) :
    ∃ a : X → Bool, (∀ x, x ≠ p → x ≠ q → a x = c x) ∧ Respects l a ∧ a p ≠ a q := by
  -- the colour of `p` is determined by its partner, or by the partner of `q`
  let v : Bool := if l p = p ∨ l p = q then (if l q = q ∨ l q = p then true else c (l q)) else !c (l p)
  let a : X → Bool := fun x => if x = p then v else if x = q then !v else c x
  have a1 : a p = v := by simp [a]
  have a2 : a q = !v := by simp [a, hpq.symm]
  have a3 : ∀ x, x ≠ p → x ≠ q → a x = c x := fun x h h' => by simp [a, h, h']
  have hp : l p ≠ p → l p ≠ q → c (l p) = !v := by
    intro h h'
    simp only [v, h, h', or_self, ite_false, Bool.not_not]
  have hq : l q ≠ q → l q ≠ p → c (l q) = v := by
    intro h h'
    by_cases h1 : l p = p ∨ l p = q
    · simp only [v, h1, h, h', or_self, ite_true, ite_false]
    · have h2 := h1
      rw [not_or] at h2
      have h3 := hc (l p)
      have h4 : contractPair l p q (l p) = l q := by
        unfold contractPair
        rw [ite_eq_right h1, hl, ite_eq_left rfl, ite_eq_right (by tauto)]
      rw [h4] at h3
      have h5 : l q ≠ l p := fun h => hpq (by rw [← hl p, ← h, hl])
      have h6 := h3 h5
      rw [hp h2.1 h2.2] at h6
      revert h6; cases v <;> cases c (l q) <;> simp
  refine ⟨a, a3, fun x hx => ?_, by rw [a1, a2]; cases v <;> simp⟩
  by_cases e1 : x = p
  · subst e1
    rw [a1]
    by_cases e2 : l x = q
    · rw [e2, a2]; cases v <;> simp
    · rw [a3 _ hx e2, hp hx e2]; cases v <;> simp
  by_cases e2 : x = q
  · subst e2
    rw [a2]
    by_cases e3 : l x = p
    · rw [e3, a1]; cases v <;> simp
    · rw [a3 _ e3 hx, hq hx e3]; cases v <;> simp
  rw [a3 x e1 e2]
  by_cases e3 : l x = p
  · have e4 : l p = x := by rw [← e3, hl]
    rw [e3, a1]
    have := hp (by rw [e4]; exact e1) (by rw [e4]; exact e2)
    rw [e4] at this; rw [this]; cases v <;> simp
  by_cases e4 : l x = q
  · have e5 : l q = x := by rw [← e4, hl]
    rw [e4, a2]
    have := hq (by rw [e5]; exact e2) (by rw [e5]; exact e1)
    rw [e5] at this; rw [this]; cases v <;> simp
  rw [a3 _ e3 e4]
  have h1 := hc x
  have h2 : contractPair l p q x = l x := by
    unfold contractPair
    rw [ite_eq_right (by tauto), ite_eq_right e3, ite_eq_right e4]
  rw [h2] at h1; exact h1 hx

/-- All pairs of a set of ports with a pairing are removed. -/
theorem contract_all (σ : X → X) : ∀ (n : ℕ) (F : Finset X), #F = n → (∀ x ∈ F, σ x ∈ F) → (∀ x ∈ F, σ (σ x) = x) →
    (∀ x ∈ F, σ x ≠ x) → ∀ l : X → X, (∀ x, l (l x) = x) → ∃ l' : X → X, (∀ x, l' (l' x) = x) ∧ (∀ x ∈ F, l' x = x) ∧
      (∀ x, l x = x → l' x = x) ∧ ∀ c, Respects l' c → ∃ a : X → Bool, (∀ x ∉ F, a x = c x) ∧ Respects l a ∧
        ∀ x ∈ F, a x ≠ a (σ x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hF h1 h2 h3 l hl
    rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨l, hl, by simp, fun _ h => h, fun c hc => ⟨c, fun _ _ => rfl, hc, by simp⟩⟩
    have hpq : p ≠ σ p := (h3 p hp).symm
    have hq := h1 p hp
    let F' := (F.erase p).erase (σ p)
    have hF' : ∀ x, x ∈ F' ↔ x ≠ σ p ∧ x ≠ p ∧ x ∈ F := fun x => by simp only [F', mem_erase]
    have hlt : #F' < n := by
      rw [← hF]; exact card_lt_card ⟨(erase_subset _ _).trans (erase_subset _ _), fun h => ((hF' p).1 (h hp)).2.1 rfl⟩
    obtain ⟨l', h4, h5, h6, h7⟩ := ih _ hlt F' rfl (fun x hx => by
        obtain ⟨h8, h9, h10⟩ := (hF' x).1 hx
        refine (hF' _).2 ⟨fun h => h9 ?_, fun h => h8 ?_, h1 x h10⟩
        · rw [← h2 x h10, h, h2 p hp]
        · rw [← h, h2 x h10]) (fun x hx => h2 x ((hF' x).1 hx).2.2) (fun x hx => h3 x ((hF' x).1 hx).2.2)
      (contractPair l p (σ p)) (contractPair_involutive hl hpq)
    have fixp : ∀ x, x = p ∨ x = σ p → l' x = x := fun x hx => h6 x (by unfold contractPair; rw [ite_eq_left hx])
    refine ⟨l', h4, fun x hx => ?_, fun x hx => ?_, fun c hc => ?_⟩
    · by_cases h8 : x = p ∨ x = σ p
      · exact fixp x h8
      · rw [not_or] at h8; exact h5 x ((hF' x).2 ⟨h8.2, h8.1, hx⟩)
    · by_cases h8 : x = p ∨ x = σ p
      · exact fixp x h8
      · refine h6 x ?_
        have h9 := h8
        rw [not_or] at h9
        unfold contractPair
        rw [ite_eq_right h8, hx, ite_eq_right h9.1, ite_eq_right h9.2]
    · obtain ⟨b, h8, h9, h10⟩ := h7 c hc
      obtain ⟨a, h11, h12, h13⟩ := contractPair_extend hl hpq h9
      have hne : ∀ x ∉ F, x ≠ p ∧ x ≠ σ p := fun x hx => ⟨fun h => hx (h ▸ hp), fun h => hx (h ▸ hq)⟩
      refine ⟨a, fun x hx => ?_, h12, fun x hx => ?_⟩
      · rw [h11 x (hne x hx).1 (hne x hx).2]
        exact h8 x fun h => hx ((hF' x).1 h).2.2
      · by_cases e1 : x = p
        · rw [e1]; exact h13
        by_cases e2 : x = σ p
        · rw [e2, h2 p hp]; exact h13.symm
        have h14 : x ∈ F' := (hF' x).2 ⟨e2, e1, hx⟩
        have h15 : σ x ≠ p := fun h => e2 (by rw [← h, h2 x hx])
        have h16 : σ x ≠ σ p := fun h => e1 (by rw [← h2 x hx, h, h2 p hp])
        rw [h11 x e1 e2, h11 _ h15 h16]; exact h10 x h14

section gluing
variable {W : Type} [DecidableEq W] {P : W → Type} [∀ w, DecidableEq (P w)] [∀ w, Fintype (P w)]

/-- The colours at every node in `H` belong to its relation. -/
def ProperOn (R : ∀ w, Set (P w → Bool)) (H : Set W) (c : (Σ w, P w) → Bool) : Prop :=
  ∀ w ∈ H, (fun p => c ⟨w, p⟩) ∈ R w

/-- A configuration, given by a set of nodes and links `m` between them, is reducible: some pairing `σ` of its free
ports is universally valid for the relation on the free ports. -/
def ReducibleConfiguration (R : ∀ w, Set (P w → Bool)) (H : Finset W) (m : (Σ w, P w) → Σ w, P w) : Prop :=
  ∃ σ : (Σ w, P w) → Σ w, P w, (∀ x, x.1 ∈ H → m x = x → (σ x).1 ∈ H ∧ m (σ x) = σ x ∧ σ (σ x) = x ∧ σ x ≠ x) ∧
    ∀ a : (Σ w, P w) → Bool, (∀ x, x.1 ∈ H → m x = x → a x ≠ a (σ x)) →
      ∃ c, ProperOn R H c ∧ Respects m c ∧ ∀ x, x.1 ∈ H → m x = x → c x = a x

/-- **Proposition 14.2.** Let a gluing with links `l` have no proper colouring, and let the nodes in `H` with some of the
links between them form a reducible configuration. Then the nodes outside `H` have a gluing without proper colouring. -/
theorem exists_smaller_gluing [Fintype W] (R : ∀ w, Set (P w → Bool)) {l : (Σ w, P w) → Σ w, P w} (hl : ∀ x, l (l x) = x)
    (hno : ¬ ∃ c, ProperOn R Set.univ c ∧ Respects l c) (H : Finset W) {m : (Σ w, P w) → Σ w, P w}
    (hm : ∀ x, m x ≠ x → x.1 ∈ H ∧ m x = l x) (hmH : ∀ x, m (m x) = x) (hred : ReducibleConfiguration R H m) :
    ∃ l' : (Σ w : {w // w ∉ H}, P w) → Σ w : {w // w ∉ H}, P w, (∀ x, l' (l' x) = x) ∧
      ¬ ∃ c : (Σ w : {w // w ∉ H}, P w) → Bool, (∀ w : {w // w ∉ H}, (fun p => c ⟨w, p⟩) ∈ R w) ∧ Respects l' c := by
  classical
  obtain ⟨σ, hσ, hext⟩ := hred
  let F : Finset (Σ w, P w) := univ.filter fun x => x.1 ∈ H ∧ m x = x
  have hF : ∀ x, x ∈ F ↔ x.1 ∈ H ∧ m x = x := fun x => by simp [F]
  -- the links that do not belong to the configuration
  let l₀ : (Σ w, P w) → Σ w, P w := fun x => if m x = x then l x else x
  have hfix : ∀ x, m x = x → m (l x) = l x := by
    intro x hx
    by_contra h
    have h1 := (hm _ h).2
    rw [hl] at h1
    have h2 := hmH (l x)
    rw [h1, hx] at h2
    rw [← h2] at h1; exact h (by rw [← h2]; exact hx)
  have hl₀ : ∀ x, l₀ (l₀ x) = x := by
    intro x
    by_cases h : m x = x
    · simp only [l₀, h, ite_true, hfix x h, hl]
    · simp only [l₀, h, ite_false]
  obtain ⟨l', h1, h2, h3, h4⟩ := contract_all σ _ F rfl (fun x hx => by
      obtain ⟨h5, h6⟩ := (hF x).1 hx
      exact (hF _).2 ⟨(hσ x h5 h6).1, (hσ x h5 h6).2.1⟩)
    (fun x hx => (hσ x ((hF x).1 hx).1 ((hF x).1 hx).2).2.2.1) (fun x hx => (hσ x ((hF x).1 hx).1 ((hF x).1 hx).2).2.2.2) l₀ hl₀
  -- ports of nodes in `H` have no link any more
  have hH : ∀ x : Σ w, P w, x.1 ∈ H → l' x = x := by
    intro x hx
    by_cases h : m x = x
    · exact h2 x ((hF x).2 ⟨hx, h⟩)
    · exact h3 x (by simp only [l₀, h, ite_false])
  have hout : ∀ x : Σ w, P w, x.1 ∉ H → (l' x).1 ∉ H := by
    intro x hx h
    have := hH _ h
    rw [h1] at this; rw [← this] at h; exact hx h
  let up : (Σ w : {w // w ∉ H}, P w) → Σ w, P w := fun x => ⟨x.1.1, x.2⟩
  let down : ∀ x : Σ w, P w, x.1 ∉ H → Σ w : {w // w ∉ H}, P w := fun x hx => ⟨⟨x.1, hx⟩, x.2⟩
  refine ⟨fun x => down (l' (up x)) (hout _ x.1.2), fun x => ?_, ?_⟩
  · change down (l' (up (down (l' (up x)) _))) _ = x
    have h5 : up (down (l' (up x)) (hout _ x.1.2)) = l' (up x) := rfl
    have h6 : l' (up (down (l' (up x)) (hout _ x.1.2))) = up x := by rw [h5, h1]
    have h7 : ∀ y (hy : y.1 ∉ H), y = up x → down y hy = x := by rintro _ hy rfl; rfl
    exact h7 _ _ h6
  · rintro ⟨c, hc, hcl⟩
    apply hno
    let c' : (Σ w, P w) → Bool := fun x => if h : x.1 ∉ H then c (down x h) else true
    have hc' : Respects l' c' := by
      intro x hx
      have h5 : x.1 ∉ H := fun h => hx (hH x h)
      have h6 := hout x h5
      simp only [c', h5, h6, not_false_iff, dite_true]
      refine hcl (down x h5) fun h => hx ?_
      exact congrArg up h
    obtain ⟨a, h5, h6, h7⟩ := h4 c' hc'
    obtain ⟨b, h8, h9, h10⟩ := hext a fun x hx hx' => h7 x ((hF x).2 ⟨hx, hx'⟩)
    refine ⟨fun x => if x.1 ∈ H then b x else a x, fun w _ => ?_, fun x hx => ?_⟩
    · by_cases h : w ∈ H
      · simp only [h, ite_true]; exact h8 w h
      · simp only [h, ite_false]
        have h11 := hc ⟨w, h⟩
        convert h11 using 2 with p
        rw [h5 _ fun h' => h ((hF _).1 h').1]
        simp only [c', h, not_false_iff, dite_true]; rfl
    · by_cases h11 : m x = x
      · -- a link outside the configuration
        have h12 : l₀ x = l x := by simp only [l₀, h11, ite_true]
        have h13 := h6 x (by rw [h12]; exact hx)
        rw [h12] at h13
        have key : ∀ y, m y = y → (if y.1 ∈ H then b y else a y) = a y := fun y hy => by
          split_ifs with h
          · exact h10 y h hy
          · rfl
        change (if x.1 ∈ H then b x else a x) ≠ if (l x).1 ∈ H then b (l x) else a (l x)
        rw [key x h11, key _ (hfix x h11)]; exact h13
      · obtain ⟨h12, h13⟩ := hm x h11
        have h14 : (l x).1 ∈ H := by
          rw [← h13]
          exact (hm (m x) (by rw [hmH]; exact Ne.symm h11)).1
        have h15 := h9 x h11
        rw [h13] at h15
        simp only [h12, h14, ite_true]; exact h15

end gluing

end Trailcore
