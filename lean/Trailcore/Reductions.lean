import Trailcore.Weights
import Trailcore.Lift
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Reductions for the complexity theorems

Theorems 12 and 16. For a system `D` that is not a polymatroid, colouring problems reduce to edge colouring
of typed graphs that satisfy the local condition. The typed graphs have size at most a constant times
`|V| |C|`. Together with the NP-completeness of `n`-colourability of graphs (`n ≥ 3`) and of the
2-colourability of 3-uniform hypergraphs these theorems give the NP-completeness statements. The
classical hardness results and the running time of the construction are not formalised.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T] [DecidableEq T] {D : Set (T → ℕ)} {n : ℕ}

/-- A rigid pair with three free slots, one of them given. -/
theorem exists_three_slots {P P₁ : T → ℕ} (h : ¬ ∑ t, ((P₁ t - P t) + (P t - P₁ t)) ≤ 2)
    (γ : FreeA P P₁ ⊕ FreeB P P₁) : ∃ α β : FreeA P P₁ ⊕ FreeB P P₁, α ≠ β ∧ α ≠ γ ∧ β ≠ γ := by
  have h1 : 2 < Fintype.card (FreeA P P₁ ⊕ FreeB P P₁) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← sum_add_distrib]; omega
  obtain ⟨a, b, c, h2, h3, h4⟩ := Fintype.two_lt_card_iff.1 h1
  by_cases ha : a = γ
  · subst ha; exact ⟨b, c, h4, h2.symm, h3.symm⟩
  · by_cases hb : b = γ
    · subst hb; exact ⟨a, c, h3, h2, h4.symm⟩
    · exact ⟨a, b, h2, ha, hb⟩

/-- **Theorem 16, graphs.** If some rigid pair of `D` is not close, `n`-colourability of graphs reduces to
`n`-edge-colourability of typed graphs that satisfy the local condition. -/
theorem graph_reduction (hD : IsLowerSet D) (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n)
    (hR : ¬ RigidBound D n) : ∃ K : ℕ, ∀ (V : Type) [Finite V] (Γ : SimpleGraph V), ∃ G : TypedGraph T,
      Nat.card G.E ≤ Nat.card V ^ 3 * K ∧ G.Coverable D n ∧ (G.Colourable D n ↔ Γ.Colorable n) := by
  unfold RigidBound at hR
  push Not at hR
  obtain ⟨P, P₁, h, hsum⟩ := hR
  have hsum := not_le.2 hsum
  obtain ⟨γ⟩ : Nonempty (FreeA P P₁ ⊕ FreeB P P₁) := by
    refine Fintype.card_pos_iff.1 ?_
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← sum_add_distrib]; omega
  obtain ⟨α, β, h1, h2, h3⟩ := exists_three_slots hsum γ
  obtain ⟨m, hm1, hm, hm'⟩ := exists_max_multiple hfin (typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁)) (hunit _)
  obtain ⟨K, hK⟩ := h.nae hD hn h1 h2 h3 rfl hm1 hm hm'
  refine ⟨K, fun V _ Γ => ?_⟩
  obtain ⟨G, hcard, hG, hiff⟩ := hK V {p : V × V // Γ.Adj p.1 p.2} fun c s => if s = 0 then c.1.2 else c.1.1
  refine ⟨G, hcard.trans (Nat.mul_le_mul_right _ ?_), hG, hiff.trans ⟨?_, ?_⟩⟩
  · have h4 : Nat.card {p : V × V // Γ.Adj p.1 p.2} ≤ Nat.card V * Nat.card V := by
      rw [← Nat.card_prod]; exact Finite.card_subtype_le _
    calc _ ≤ Nat.card V * (Nat.card V * Nat.card V) := Nat.mul_le_mul_left _ h4
      _ = Nat.card V ^ 3 := by ring
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk f fun {x y} hxy heq => ?_⟩
    obtain ⟨s, s', h4⟩ := hf ⟨(x, y), hxy⟩
    apply h4
    by_cases hs : s = 0 <;> by_cases hs' : s' = 0 <;> simp [hs, hs', heq]
  · rintro ⟨f⟩
    refine ⟨f, fun c => ⟨⟨1, by omega⟩, 0, ?_⟩⟩
    have h4 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
    simp only [h4, ite_true, ite_false]
    exact f.valid c.2

/-- **Theorem 16, hypergraphs.** Suppose that some rigid pair is not close, and that `D` contains twice
every unit vector or that there are at most two types. Then colouring the points of a set with `n` colours
so that no triple of a given list is constant reduces to edge colouring of typed graphs that satisfy the
local condition. -/
theorem triple_reduction (hD : IsLowerSet D) (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n)
    (hR : ¬ RigidBound D n) (hT : (∀ t, Pi.single t 2 ∈ D) ∨ Fintype.card T ≤ 2) :
    ∃ K : ℕ, ∀ (V C : Type) [Finite V] [Finite C] (x y z : C → V), ∃ G : TypedGraph T,
      Nat.card G.E ≤ Nat.card V * Nat.card C * K ∧ G.Coverable D n ∧
        (G.Colourable D n ↔ ∃ f : V → Fin n, ∀ c, ¬ (f (x c) = f (y c) ∧ f (y c) = f (z c))) := by
  unfold RigidBound at hR
  push Not at hR
  obtain ⟨P, P₁, h, hsum⟩ := hR
  have hsum := not_le.2 hsum
  -- a free slot whose type can be used twice
  obtain ⟨γ, hγ⟩ : ∃ γ : FreeA P P₁ ⊕ FreeB P P₁,
      Pi.single (typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁)) 2 ∈ D := by
    rcases hT with hT | hT
    · obtain ⟨γ⟩ : Nonempty (FreeA P P₁ ⊕ FreeB P P₁) := by
        refine Fintype.card_pos_iff.1 ?_
        rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [← sum_add_distrib]; omega
      exact ⟨γ, hT _⟩
    · obtain ⟨t, ht⟩ : ∃ t, 2 ≤ (P₁ t - P t) + (P t - P₁ t) := by
        by_contra hc
        push Not at hc
        have h1 : ∑ t, ((P₁ t - P t) + (P t - P₁ t)) ≤ ∑ _t : T, 1 := sum_le_sum fun t _ => by
          have := hc t; omega
        rw [sum_const, card_univ, smul_eq_mul, mul_one] at h1
        omega
      have hle : ∀ {Q : T → ℕ}, Q ∈ D → 2 ≤ Q t → Pi.single t 2 ∈ D := fun {Q} hQ h2 => hD (fun s => by
        by_cases hs : s = t
        · subst hs; simpa using h2
        · simp [Pi.single_eq_of_ne hs]) hQ
      by_cases h1 : 0 < P₁ t - P t
      · exact ⟨.inl ⟨t, ⟨0, h1⟩⟩, hle h.mem₁ (by omega)⟩
      · exact ⟨.inr ⟨t, ⟨0, by omega⟩⟩, hle h.mem (by omega)⟩
  obtain ⟨α, β, h1, h2, h3⟩ := exists_three_slots hsum γ
  obtain ⟨m, hm1, hm, hm'⟩ := exists_max_multiple hfin (typeAB (free γ : SlotA n P P₁ ⊕ SlotB n P P₁)) (hunit _)
  have hm2 : 2 ≤ m := by
    by_contra hc
    have : m = 1 := by omega
    subst this; exact hm' hγ
  obtain ⟨K, hK⟩ := h.nae hD hn h1 h2 h3 rfl hm1 hm hm'
  refine ⟨K, fun V C _ _ x y z => ?_⟩
  obtain ⟨G, hcard, hG, hiff⟩ := hK V C fun c s => if s = 0 then x c else if (s : ℕ) = 1 then y c else z c
  refine ⟨G, hcard, hG, hiff.trans (exists_congr fun f => forall_congr' fun c => ?_)⟩
  have e1 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  have e2 : (⟨2, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h => by simpa using congrArg Fin.val h
  constructor
  · rintro ⟨s, s', h4⟩ ⟨h5, h6⟩
    apply h4
    have : ∀ s : Fin (m + 1), f (if s = 0 then x c else if (s : ℕ) = 1 then y c else z c) = f (z c) := by
      intro s; split_ifs
      · exact h5.trans h6
      · exact h6
      · rfl
    rw [this, this]
  · intro h4
    by_contra hc
    push Not at hc
    have h5 := hc 0 ⟨1, by omega⟩
    have h6 := hc 0 ⟨2, by omega⟩
    simp only [e1, e2, ite_true, ite_false] at h5 h6
    simp only [show (2 : ℕ) ≠ 1 by decide, ite_false] at h6
    exact h4 ⟨h5, h5.symm.trans h6⟩

/-- A finite convex system that is not a polymatroid has a rigid pair that is not close. -/
theorem not_rigidBound (hD : IsLowerSet D) (hfin : D.Finite) (hne : D.Nonempty)
    (hconv : ∀ x, toR x ∈ convexHull ℝ (toR '' D) → x ∈ D)
    (h : ¬ ∃ f, IsPolymatroidRank f ∧ D = intPolymatroid f) : ¬ RigidBound D n :=
  fun hR => h ⟨rankOf D, eq_intPolymatroid hR hD hfin hne hconv⟩

/-- **Theorem 12.** For weights `b < a` in `(0, 1]` that violate condition 3 of Theorem 10 and `n ≥ 2`,
graph colouring with `n` colours and colouring without constant triples with `n` colours reduce to edge
colouring into unit bins for graphs with weights `a`, `b` in which `n` bins suffice at every vertex. -/
theorem weight_reduction {a b : ℝ} (hb0 : 0 < b) (hab : b < a) (ha1 : a ≤ 1) (hW : ¬ WeightCondition {a, b})
    {n : ℕ} (hn : 2 ≤ n) :
    (∃ K : ℕ, ∀ (V : Type) [Finite V] (Γ : SimpleGraph V), ∃ G : TypedGraph Bool,
      Nat.card G.E ≤ Nat.card V ^ 3 * K ∧ G.Coverable (bins a b) n ∧
        (G.Colourable (bins a b) n ↔ Γ.Colorable n)) ∧
    ∃ K : ℕ, ∀ (V C : Type) [Finite V] [Finite C] (x y z : C → V), ∃ G : TypedGraph Bool,
      Nat.card G.E ≤ Nat.card V * Nat.card C * K ∧ G.Coverable (bins a b) n ∧
        (G.Colourable (bins a b) n ↔ ∃ f : V → Fin n, ∀ c, ¬ (f (x c) = f (y c) ∧ f (y c) = f (z c))) := by
  have ha0 := hb0.trans hab
  have hb1 := hab.le.trans ha1
  have hlow := bins_isLowerSet ha0 hb0
  have hfin := bins_finite hb0 hab hb1
  have hunit := bins_unit ha1 hb1
  have hconv : ∀ x, toR x ∈ convexHull ℝ (toR '' bins a b) → x ∈ bins a b := by
    intro x hx
    have h3 : convexHull ℝ (toR '' bins a b) ⊆ {y | y true * a + y false * b ≤ 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩; exact hy
      · intro y hy z hz p q hp hq hpq
        have hy : y true * a + y false * b ≤ 1 := hy
        have hz : z true * a + z false * b ≤ 1 := hz
        change (p * y true + q * z true) * a + (p * y false + q * z false) * b ≤ 1
        nlinarith
    exact h3 hx
  have hR : ¬ RigidBound (bins a b) n := by
    refine not_rigidBound hlow hfin ⟨_, hunit true⟩ hconv ?_
    rintro ⟨f, hf, hD⟩
    apply hW
    refine weightCondition_of_box (by rintro w (rfl | rfl) <;> constructor <;> assumption) ?_
    rintro a' (rfl | rfl) b' (rfl | rfl) h
    · exact absurd h (lt_irrefl _)
    · exact ⟨_, _, _, hD.trans (intPolymatroid_eq_box f hf.empty)⟩
    · exact absurd (h.trans hab) (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
  exact ⟨graph_reduction hlow hfin hunit hn hR, triple_reduction hlow hfin hunit hn hR (.inr (by simp))⟩

end Trailcore
