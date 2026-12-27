import Trailcore.TwoTypes

/-!
# A system with a hole

Example 10.6: the set of all `x ∈ ℕ³` with `x₁ + x₂ + x₃ ≤ 3` other than `(1, 1, 1)` does not have property `K_2`. Its
convex hull is a polymatroid. So Theorem 15 does not describe the systems with property `K_2` that are not convex.
-/

namespace Trailcore

open Finset

/-- The integer points of a simplex without the point `(1, 1, 1)`. -/
def holeSystem : Set (Fin 3 → ℕ) := {x | x 0 + x 1 + x 2 ≤ 3 ∧ ¬ (x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1)}

/-- Numbers of parallel edges of the nine bundles of the graph. -/
def holeMult : Fin 9 → ℕ := ![2, 1, 2, 3, 3, 2, 3, 1, 1]

/-- Types of the bundles. -/
def holeType : Fin 9 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 2, 2]

/-- The edges. -/
abbrev HoleEdge : Type := Σ b : Fin 9, Fin (holeMult b)

/-- Left ends: the vertices `0`, `1`, and private vertices for the bundles `3` and `6`. -/
def holeLeft (e : HoleEdge) : Fin 2 ⊕ HoleEdge :=
  if e.1 = 3 ∨ e.1 = 6 then .inr e else .inl (![1, 0, 1, 0, 0, 1, 0, 0, 0] e.1)

/-- Right ends. -/
def holeRight (e : HoleEdge) : Fin 3 := ![1, 2, 2, 0, 2, 0, 1, 1, 0] e.1

/-- The graph, with 18 edges. -/
def holeGraph : TypedGraph (Fin 3) := ⟨HoleEdge, Fin 2 ⊕ HoleEdge, Fin 3, holeLeft, holeRight, fun e => holeType e.1⟩

theorem cls_eq_filter {E V : Type} [Fintype E] [DecidableEq V] {n : ℕ} (f : E → V) (c : E → Fin n) (v : V) (i : Fin n) :
    cls f c v i = univ.filter fun e => f e = v ∧ c e = i := by ext e; simp [mem_cls]

/-- A decidable form of the constraint. -/
theorem cnt_mem_holeSystem {A : Finset HoleEdge} : cnt (fun e : HoleEdge => holeType e.1) A ∈ holeSystem ↔
    #(A.filter fun e => holeType e.1 = 0) + #(A.filter fun e => holeType e.1 = 1) + #(A.filter fun e => holeType e.1 = 2) ≤ 3 ∧
      ¬ (#(A.filter fun e => holeType e.1 = 0) = 1 ∧ #(A.filter fun e => holeType e.1 = 1) = 1 ∧
        #(A.filter fun e => holeType e.1 = 2) = 1) := by
  change (cnt _ A 0 + cnt _ A 1 + cnt _ A 2 ≤ 3 ∧ ¬ (cnt _ A 0 = 1 ∧ cnt _ A 1 = 1 ∧ cnt _ A 2 = 1)) ↔ _
  rw [cnt_apply, cnt_apply, cnt_apply]

/-- A colouring that shows that the star of a vertex is a sum of two members: the numbers of edges of the first colour. -/
def holeColour (m : Fin 9 → ℕ) (e : HoleEdge) : Fin 2 := if (e.2 : ℕ) < m e.1 then 0 else 1

theorem hole_coverable : holeGraph.Coverable holeSystem 2 := by
  constructor
  · intro v
    have h : ∀ v : Fin 2 ⊕ HoleEdge, ∀ i : Fin 2,
        cnt (fun e : HoleEdge => holeType e.1) (cls holeLeft (holeColour ![1, 1, 1, 0, 0, 1, 0, 1, 1]) v i) ∈ holeSystem := by
      intro v i
      rw [cls_eq_filter, cnt_mem_holeSystem]
      revert v i; decide +kernel
    exact ⟨_, h v⟩
  · intro v
    have h : ∀ v : Fin 3, ∀ i : Fin 2, cnt (fun e : HoleEdge => holeType e.1)
        (cls holeRight (holeColour ![0, 1, 2, 3, 0, 0, 2, 1, 0]) v i) ∈ holeSystem := by
      intro v i
      rw [cls_eq_filter, cnt_mem_holeSystem]
      revert v i; decide +kernel
    exact ⟨_, h v⟩

/-- The number of edges of a type and a colour at a vertex, as a sum over bundles. -/
theorem hole_sum (c : HoleEdge → Fin 2) {V : Type} [DecidableEq V] (f : HoleEdge → V) (p : V) (B : Finset (Fin 9)) (i : Fin 2)
    (t : Fin 3) (hB : ∀ e, (f e = p ∧ holeType e.1 = t) ↔ e.1 ∈ B) : #((cls f c p i).filter fun e => holeType e.1 = t) =
      ∑ b ∈ B, #(univ.filter fun k : Fin (holeMult b) => c ⟨b, k⟩ = i) := by
  have h1 : (cls f c p i).filter (fun e => holeType e.1 = t) = B.sigma fun b => univ.filter fun k => c ⟨b, k⟩ = i := by
    ext ⟨b, k⟩
    have := hB ⟨b, k⟩
    rw [mem_filter, mem_cls, mem_sigma, mem_filter, ← this]
    simp only [mem_univ, true_and]; tauto
  rw [h1, card_sigma]

/-- The constraint for a vector. -/
def holeOk (a b c : ℕ) : Prop := a + b + c ≤ 3 ∧ ¬ (a = 1 ∧ b = 1 ∧ c = 1)

/-- The constraint as a test. -/
def holeB (a b c : ℕ) : Bool := decide (a + b + c ≤ 3) && !(a == 1 && b == 1 && c == 1)

theorem holeB_of_ok {a b c : ℕ} (h : holeOk a b c) : holeB a b c = true := by
  unfold holeB; unfold holeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨h.1, by tauto⟩

/-- No numbers of edges of the first colour in the bundles satisfy all constraints. -/
theorem hole_arith : ∀ x0 < 3, ∀ x1 < 2, ∀ x2 < 3, ∀ x3 < 4, ∀ x4 < 4, ∀ x5 < 3, ∀ x6 < 4, ∀ x7 < 2, ∀ x8 < 2,
    (holeB (x0 + x2) x5 0 && holeB (2 - x0 + (2 - x2)) (2 - x5) 0 && holeB (x1 + x2) x4 0 &&
      holeB (1 - x1 + (2 - x2)) (3 - x4) 0 && holeB x0 x6 x7 && holeB (2 - x0) (3 - x6) (1 - x7) && holeB x3 x5 x8 &&
      holeB (3 - x3) (2 - x5) (1 - x8) && holeB x1 x4 (x7 + x8) && holeB (1 - x1) (3 - x4) (1 - x7 + (1 - x8))) = false := by
  have h : ((List.range 3).all fun x0 => (List.range 2).all fun x1 => (List.range 3).all fun x2 => (List.range 4).all fun
      x3 => (List.range 4).all fun x4 => (List.range 3).all fun x5 => (List.range 4).all fun x6 => (List.range
      2).all fun x7 => (List.range 2).all fun x8 =>
      !(holeB (x0 + x2) x5 0 && holeB (2 - x0 + (2 - x2)) (2 - x5) 0 && holeB (x1 + x2) x4 0 &&
      holeB (1 - x1 + (2 - x2)) (3 - x4) 0 && holeB x0 x6 x7 && holeB (2 - x0) (3 - x6) (1 - x7) && holeB x3 x5 x8 &&
      holeB (3 - x3) (2 - x5) (1 - x8) && holeB x1 x4 (x7 + x8) && holeB (1 - x1) (3 - x4) (1 - x7 + (1 - x8)))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  exact h

theorem hole_not_colourable (c : HoleEdge → Fin 2)
    (hl : ∀ v i, cnt (fun e : HoleEdge => holeType e.1) (cls holeLeft c v i) ∈ holeSystem)
    (hr : ∀ v i, cnt (fun e : HoleEdge => holeType e.1) (cls holeRight c v i) ∈ holeSystem) : False := by
  -- the numbers of edges of the two colours in the bundles
  obtain ⟨m, hm⟩ : ∃ m : Fin 9 → Fin 2 → ℕ, ∀ b i, #(univ.filter fun k : Fin (holeMult b) => c ⟨b, k⟩ = i) = m b i := ⟨_, fun _ _ => rfl⟩
  have hadd : ∀ b, m b 0 ≤ holeMult b ∧ m b 1 = holeMult b - m b 0 := by
    intro b
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (holeMult b)))) fun k => c ⟨b, k⟩ = 0
    rw [card_univ, Fintype.card_fin, hm] at h1
    have h2 : #(univ.filter fun k => ¬ c ⟨b, k⟩ = 0) = m b 1 := by
      rw [← hm]; congr 1; ext k; simp only [mem_filter, mem_univ, true_and]
      generalize c ⟨b, k⟩ = x; revert x; decide
    omega
  have key : ∀ {V : Type} [DecidableEq V] (f : HoleEdge → V) (p : V) (B₀ B₁ B₂ : Finset (Fin 9)) (i : Fin 2),
      cnt (fun e : HoleEdge => holeType e.1) (cls f c p i) ∈ holeSystem → (∀ e, (f e = p ∧ holeType e.1 = 0) ↔ e.1 ∈ B₀) →
      (∀ e, (f e = p ∧ holeType e.1 = 1) ↔ e.1 ∈ B₁) → (∀ e, (f e = p ∧ holeType e.1 = 2) ↔ e.1 ∈ B₂) →
      holeOk (∑ b ∈ B₀, m b i) (∑ b ∈ B₁, m b i) (∑ b ∈ B₂, m b i) := by
    intro V _ f p B₀ B₁ B₂ i h h0 h1 h2
    have h := cnt_mem_holeSystem.1 h
    rw [hole_sum c f p B₀ i 0 h0, hole_sum c f p B₁ i 1 h1, hole_sum c f p B₂ i 2 h2] at h
    simp only [hm] at h; exact h
  have a0 := fun i => key holeLeft (.inl 1) {0, 2} {5} ∅ i (hl _ i) (by decide) (by decide) (by decide)
  have a1 := fun i => key holeRight 2 {1, 2} {4} ∅ i (hr _ i) (by decide) (by decide) (by decide)
  have a2 := fun i => key holeRight 1 {0} {6} {7} i (hr _ i) (by decide) (by decide) (by decide)
  have a3 := fun i => key holeRight 0 {3} {5} {8} i (hr _ i) (by decide) (by decide) (by decide)
  have a4 := fun i => key holeLeft (.inl 0) {1} {4} {7, 8} i (hl _ i) (by decide) (by decide) (by decide)
  simp only [sum_singleton, sum_empty, sum_pair (show (0 : Fin 9) ≠ 2 by decide)] at a0
  simp only [sum_singleton, sum_empty, sum_pair (show (1 : Fin 9) ≠ 2 by decide)] at a1
  simp only [sum_singleton] at a2 a3
  simp only [sum_singleton, sum_pair (show (7 : Fin 9) ≠ 8 by decide)] at a4
  have e : ∀ b, m b 1 = holeMult b - m b 0 := fun b => (hadd b).2
  have l : ∀ b, m b 0 < holeMult b + 1 := fun b => Nat.lt_succ_of_le (hadd b).1
  have b0 := a0 1; have b1 := a1 1; have b2 := a2 1; have b3 := a3 1; have b4 := a4 1
  simp only [e] at b0 b1 b2 b3 b4
  have b0 : holeOk (2 - m 0 0 + (2 - m 2 0)) (2 - m 5 0) 0 := b0
  have b1 : holeOk (1 - m 1 0 + (2 - m 2 0)) (3 - m 4 0) 0 := b1
  have b2 : holeOk (2 - m 0 0) (3 - m 6 0) (1 - m 7 0) := b2
  have b3 : holeOk (3 - m 3 0) (2 - m 5 0) (1 - m 8 0) := b3
  have b4 : holeOk (1 - m 1 0) (3 - m 4 0) (1 - m 7 0 + (1 - m 8 0)) := b4
  have h := hole_arith _ (l 0) _ (l 1) _ (l 2) _ (l 3) _ (l 4) _ (l 5) _ (l 6) _ (l 7) _ (l 8)
  rw [holeB_of_ok (a0 0), holeB_of_ok b0, holeB_of_ok (a1 0), holeB_of_ok b1, holeB_of_ok (a2 0), holeB_of_ok b2,
    holeB_of_ok (a3 0), holeB_of_ok b3, holeB_of_ok (a4 0), holeB_of_ok b4] at h
  exact absurd h (by decide)

/-- The set `holeSystem` does not have property `K_2`. -/
theorem holeSystem_not_konigN : ¬ KonigN holeSystem 2 := fun h => by
  obtain ⟨c, hl, hr⟩ := h holeGraph hole_coverable
  exact hole_not_colourable c hl hr

end Trailcore
