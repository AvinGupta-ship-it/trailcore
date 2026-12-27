import Trailcore.Criteria
import Trailcore.Polymatroid

/-!
# Systems given by groups, and systems with two types

* `konigN_of_groups`: if the allowed sets are those that can be distributed to `k` groups, at most one edge
  in each group and only edges of admitted types, then the Kőnig property holds. This is the grouping
  argument in the proofs of Theorem 10 and Corollary 10.4(c).
* `konigN_box`, `box_of_konigN`: Corollary 10.4(c), the classification for two types.
-/

namespace Trailcore

open Finset

/-- **Grouping.** -/
theorem konigN_of_groups {T : Type} {D : Set (T → ℕ)} (k : ℕ) (G : ℕ → T → Prop)
    (h : ∀ {E : Type} (τ : E → T) (A : Finset E),
      cnt τ A ∈ D ↔ ∃ φ : E → ℕ, Set.InjOn φ A ∧ ∀ e ∈ A, φ e < k ∧ G (φ e) (τ e)) (n : ℕ) : KonigN D n := by
  classical
  intro Γ hΓ
  -- distribution to the groups at the vertices of one side
  have side : ∀ {V : Type} (f : Γ.E → V), (∀ v, ∃ c : Γ.E → Fin n, ∀ i, cnt Γ.type (cls f c v i) ∈ D) →
      ∃ γ : Γ.E → Fin k, (∀ e, G (γ e) (Γ.type e)) ∧ ∀ p : V × Fin k, {e | (f e, γ e) = p}.ncard ≤ n := by
    intro V f hf
    obtain ⟨c, hc⟩ := exists_allowed hf
    choose φ hφ hφG using fun v i => (h Γ.type (cls f c v i)).1 (hc v i)
    let γ : Γ.E → Fin k := fun e => ⟨φ (f e) (c e) e, (hφG _ _ e (mem_cls.2 ⟨rfl, rfl⟩)).1⟩
    refine ⟨γ, fun e => (hφG _ _ e (mem_cls.2 ⟨rfl, rfl⟩)).2, fun p => ?_⟩
    have h1 : Set.InjOn c {e | (f e, γ e) = p} := by
      intro e he e' he' hcc
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (show (f e, γ e) = p from he)
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (show (f e', γ e') = p from he')
      simp only at h1 h2 h3 h4
      have h5 : φ (f e) (c e) e = φ (f e) (c e) e' := by
        have := congrArg Fin.val (h2.trans h4.symm)
        simp only [γ] at this
        rwa [← hcc, h3, ← h1] at this
      exact hφ (f e) (c e) (mem_coe.2 (mem_cls.2 ⟨rfl, rfl⟩)) (mem_coe.2 (mem_cls.2 ⟨h3.trans h1.symm, hcc.symm⟩))
        h5
    calc _ = (c '' {e | (f e, γ e) = p}).ncard := (h1.ncard_image).symm
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨γ, hγ, hγn⟩ := side Γ.left hΓ.1
  obtain ⟨ρ, hρ, hρn⟩ := side Γ.right hΓ.2
  obtain ⟨c, hcL, hcR⟩ := konig_edge_colouring (fun e => (Γ.left e, γ e)) (fun e => (Γ.right e, ρ e)) n hγn hρn
  refine ⟨c, fun v i => (h _ _).2 ⟨fun e => γ e, fun e he e' he' hee => ?_, fun e _ => ⟨(γ e).2, hγ e⟩⟩,
    fun v i => (h _ _).2 ⟨fun e => ρ e, fun e he e' he' hee => ?_, fun e _ => ⟨(ρ e).2, hρ e⟩⟩⟩
  · obtain ⟨h1, h2⟩ := mem_cls.1 (mem_coe.1 he)
    obtain ⟨h3, h4⟩ := mem_cls.1 (mem_coe.1 he')
    exact hcL e e' (Prod.ext (h1.trans h3.symm) (Fin.ext hee)) (h2.trans h4.symm)
  · obtain ⟨h1, h2⟩ := mem_cls.1 (mem_coe.1 he)
    obtain ⟨h3, h4⟩ := mem_cls.1 (mem_coe.1 he')
    exact hcR e e' (Prod.ext (h1.trans h3.symm) (Fin.ext hee)) (h2.trans h4.symm)

theorem cnt_apply {E T : Type*} [DecidableEq T] (τ : E → T) (A : Finset E) (t : T) :
    cnt τ A t = #(A.filter fun e => τ e = t) := by unfold cnt; congr!

/-- The system `x ≤ p`, `y ≤ q`, `x + y ≤ k` for two types. -/
def box (p q k : ℕ) : Set (Bool → ℕ) := {x | x true ≤ p ∧ x false ≤ q ∧ x true + x false ≤ k}

theorem cnt_bool {E : Type} (τ : E → Bool) (A : Finset E) : cnt τ A true + cnt τ A false = #A := by
  classical
  have h1 := card_filter_add_card_filter_not (s := A) (fun e => τ e = true)
  have h2 : cnt τ A true = #(A.filter fun e => τ e = true) := by unfold cnt; congr!
  have h3 : cnt τ A false = #(A.filter fun e => ¬ τ e = true) := by unfold cnt; congr! with e; simp
  rw [h2, h3]; exact h1

/-- **Corollary 10.4(c), sufficiency.** -/
theorem konigN_box (p q k n : ℕ) : KonigN (box p q k) n := by
  classical
  refine konigN_of_groups k (fun g t => if t then g < p else k ≤ g + q) (fun {E} τ A => ?_) n
  let P : Bool → Finset E := fun b => A.filter fun e => τ e = b
  have hP : ∀ b, cnt τ A b = #(P b) := fun b => by unfold cnt; simp only [P]; congr!
  have mP : ∀ {b e}, e ∈ P b ↔ e ∈ A ∧ τ e = b := fun {b e} => mem_filter
  have hsum := cnt_bool τ A
  -- a numbering of a finite set
  have num : ∀ B : Finset E, ∃ r : E → ℕ, Set.InjOn r B ∧ ∀ e ∈ B, r e < #B := by
    intro B
    refine ⟨fun e => if he : e ∈ B then B.equivFin ⟨e, he⟩ else 0, fun e he e' he' h => ?_, fun e he => ?_⟩
    · have he : e ∈ B := he
      have he' : e' ∈ B := he'
      simp only [he, he', dite_true] at h
      have := B.equivFin.injective (Fin.ext h)
      exact congrArg Subtype.val this
    · simp only [he, dite_true]; exact (B.equivFin ⟨e, he⟩).2
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hP] at h1 h2; rw [hP, hP] at h3
    obtain ⟨r₁, hr₁, hr₁'⟩ := num (P true)
    obtain ⟨r₂, hr₂, hr₂'⟩ := num (P false)
    refine ⟨fun e => if τ e then r₁ e else k - 1 - r₂ e, fun e he e' he' hee => ?_, fun e he => ?_⟩
    · have he : e ∈ A := he
      have he' : e' ∈ A := he'
      simp only at hee
      cases h4 : τ e <;> cases h5 : τ e' <;> simp only [h4, h5, ite_true, ite_false, Bool.false_eq_true] at hee
      · have h6 := hr₂' e (mP.2 ⟨he, h4⟩)
        have h7 := hr₂' e' (mP.2 ⟨he', h5⟩)
        exact hr₂ (mem_coe.2 (mP.2 ⟨he, h4⟩)) (mem_coe.2 (mP.2 ⟨he', h5⟩)) (by omega)
      · have h6 := hr₂' e (mP.2 ⟨he, h4⟩)
        have h7 := hr₁' e' (mP.2 ⟨he', h5⟩)
        omega
      · have h6 := hr₁' e (mP.2 ⟨he, h4⟩)
        have h7 := hr₂' e' (mP.2 ⟨he', h5⟩)
        omega
      · exact hr₁ (mem_coe.2 (mP.2 ⟨he, h4⟩)) (mem_coe.2 (mP.2 ⟨he', h5⟩)) hee
    · cases h4 : τ e <;> simp only [h4, ite_true, ite_false, Bool.false_eq_true]
      · have h6 := hr₂' e (mP.2 ⟨he, h4⟩); omega
      · have h6 := hr₁' e (mP.2 ⟨he, h4⟩); omega
  · rintro ⟨φ, hφ, hG⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, ← card_range p]
      refine card_le_card_of_injOn φ (fun e he => ?_) (hφ.mono fun e he => (mP.1 he).1)
      obtain ⟨h1, h2⟩ := mP.1 he
      have := (hG e h1).2; rw [h2] at this
      exact mem_coe.2 (mem_range.2 (by simpa using this))
    · rw [hP]
      calc #(P false) ≤ #(Ico (k - q) k) := card_le_card_of_injOn φ (fun e he => by
            obtain ⟨h1, h2⟩ := mP.1 he
            have h3 := hG e h1; rw [h2] at h3
            simp only [Bool.false_eq_true, ite_false] at h3
            exact mem_coe.2 (mem_Ico.2 ⟨by omega, h3.1⟩)) (hφ.mono fun e he => (mP.1 he).1)
        _ ≤ q := by rw [Nat.card_Ico]; omega
    · rw [hsum, ← card_range k]
      exact card_le_card_of_injOn φ (fun e he => mem_coe.2 (mem_range.2 (hG e he).1)) hφ

theorem sum_bool (x : Bool → ℕ) : ∑ t, x t = x true + x false := by simp

/-- For two types the integer points of a polymatroid form a box with a bound on the sum. -/
theorem intPolymatroid_eq_box (f : Finset Bool → ℕ) (h0 : f ∅ = 0) :
    intPolymatroid f = box (f {true}) (f {false}) (f univ) := by
  ext x
  constructor
  · intro h
    have h1 := h {true}
    have h2 := h {false}
    have h3 := h univ
    rw [sum_singleton] at h1 h2; rw [sum_bool] at h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩ A
    have hA : A = ∅ ∨ A = {true} ∨ A = {false} ∨ A = univ := by revert A; decide
    rcases hA with rfl | rfl | rfl | rfl
    · simp [h0]
    · rw [sum_singleton]; exact h1
    · rw [sum_singleton]; exact h2
    · rw [sum_bool]; exact h3

/-- **Corollary 10.4(c), necessity.** For two types a system with property `K_n` for some `n ≥ 2` is given
by bounds on the two entries and on their sum. Convexity is not assumed. -/
theorem box_of_konigN {D : Set (Bool → ℕ)} {n : ℕ} (hK : KonigN D n) (hn : 2 ≤ n) (hD : IsLowerSet D)
    (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) : ∃ p q k, D = box p q k := by
  have hne : D.Nonempty := ⟨_, hunit true⟩
  have hR := hK.rigidBound hD hfin hunit hn
  refine ⟨rankOf D {true}, rankOf D {false}, rankOf D univ, Set.Subset.antisymm (fun x hx => ⟨?_, ?_, ?_⟩) ?_⟩
  · have := le_rankOf hfin hx {true}; rwa [sum_singleton] at this
  · have := le_rankOf hfin hx {false}; rwa [sum_singleton] at this
  · have := le_rankOf hfin hx univ; rwa [sum_bool] at this
  -- the two ends of the edge `x + y = k`
  have ends : ∀ b : Bool, ∃ P ∈ D, P b = rankOf D {b} ∧ P b + P (!b) = rankOf D univ := by
    intro b
    obtain ⟨P, hP, hmax⟩ := exists_greedy hR hD hfin hne (fun t => if t = b then 2 else 1)
    refine ⟨P, hP, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · have := le_rankOf hfin hP {b}; rwa [sum_singleton] at this
    · obtain ⟨y, hy, hy'⟩ := exists_rankOf hfin hne {b}
      have h1 := hmax 2 (by norm_num) y hy
      have h2 : (univ.filter fun t => (2 : ℝ) ≤ if t = b then 2 else 1) = {b} := by
        ext t; by_cases h : t = b <;> simp [h]
      rw [h2, sum_singleton, sum_singleton] at h1
      rw [sum_singleton] at hy'
      rw [← hy']; exact h1
    · have := le_rankOf hfin hP univ; rw [sum_bool] at this
      cases b
      · rw [add_comm]; exact this
      · exact this
    · obtain ⟨y, hy, hy'⟩ := exists_rankOf hfin hne univ
      have h1 := hmax 1 (by norm_num) y hy
      have h2 : (univ.filter fun t => (1 : ℝ) ≤ if t = b then 2 else 1) = univ := by
        ext t; by_cases h : t = b <;> simp [h]
      rw [h2, hy', sum_bool] at h1
      cases b
      · rw [add_comm]; exact h1
      · exact h1
  obtain ⟨P, hP, hP1, hP2⟩ := ends false
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := ends true
  simp only [Bool.not_false, Bool.not_true] at hP2 hQ2
  have evone : ∀ x : Bool → ℕ, ev (fun _ => 1) x = ((x true + x false : ℕ) : ℝ) := by
    intro x; unfold ev; simp
  have htop : ∀ x ∈ D, x true + x false ≤ rankOf D univ := fun x hx => by
    have := le_rankOf hfin hx univ; rwa [sum_bool] at this
  have hPQ : P true ≤ Q true := by
    have := le_rankOf hfin hP {true}; rw [sum_singleton] at this; omega
  -- all points of the edge are in `D`
  have hedge := no_gap hK hn hD hfin hunit (w := fun _ => 1) hP
    (fun x hx => by rw [evone, evone]; exact_mod_cast (htop x hx).trans (by omega)) (s := true) (t := false)
    (by decide) (fun x hx h => by
      rw [evone, evone] at h
      have h1 : x true + x false = P true + P false := by exact_mod_cast h
      have h2 := le_rankOf hfin hx {false}; rw [sum_singleton] at h2
      have h3 : x false ≤ P false := by omega
      refine ⟨x true - P true, funext fun b => ?_⟩
      cases b
      · simp; omega
      · simp; omega)
    (Q := Q) (m := Q true - P true) hQ (by rw [evone, evone]; norm_cast; omega) (funext fun b => by
      cases b
      · simp; omega
      · simp; omega)
  rintro x ⟨h1, h2, h3⟩
  obtain ⟨Y, hY, _, hY'⟩ := hedge (max (x true) (P true) - P true) (by omega)
  have h4 := congrFun hY' true
  have h5 := congrFun hY' false
  simp only [Pi.add_apply, Pi.single_eq_same, ne_eq, Bool.false_eq_true, not_false_eq_true, Pi.single_eq_of_ne,
    Bool.true_eq_false, add_zero] at h4 h5
  refine hD (fun b => ?_) hY
  cases b
  · change x false ≤ Y false; omega
  · change x true ≤ Y true; omega

end Trailcore
