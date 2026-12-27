import Trailcore.Path
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Steps along edges

Let `D` be a finite down-closed set of integer vectors that contains the unit vectors and has property
`K_n` for some `n ≥ 2`. Consecutive points of `D` on an edge of the convex hull of `D` differ by a unit
vector or by the difference of two unit vectors (first part of Theorem 15). Edges are described by
linear functionals `w` whose maximisers in `D` lie on a line.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T]

/-- The value of the linear functional `w` at an integer vector. -/
def ev (w : T → ℝ) (x : T → ℕ) : ℝ := ∑ t, w t * x t

theorem ev_add (w : T → ℝ) (x y : T → ℕ) : ev w (x + y) = ev w x + ev w y := by
  simp only [ev, Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]

theorem ev_single [DecidableEq T] (w : T → ℝ) (t : T) (k : ℕ) : ev w (Pi.single t k) = w t * k := by
  unfold ev
  rw [sum_eq_single t]
  · rw [Pi.single_eq_same]
  · intro s _ h; rw [Pi.single_eq_of_ne h]; simp
  · intro h; exact absurd (mem_univ _) h

theorem sum_ev {n : ℕ} (w : T → ℝ) (x : Fin n → T → ℕ) :
    ∑ i, ev w (x i) = ∑ t, w t * ((∑ i, x i t : ℕ) : ℝ) := by
  unfold ev
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.cast_sum, mul_sum]

/-- If `n` members of `D` have the largest possible total value, each of them has. -/
theorem ev_eq_of_sum {D : Set (T → ℕ)} {w : T → ℝ} {P : T → ℕ} (hmax : ∀ Q ∈ D, ev w Q ≤ ev w P) {n : ℕ}
    {x : Fin n → T → ℕ} (hx : ∀ i, x i ∈ D) (h : ∑ i, ev w (x i) = n * ev w P) (i : Fin n) :
    ev w (x i) = ev w P := by
  have h1 : ∑ i, ev w (x i) = ∑ _i : Fin n, ev w P := by rw [h]; simp
  exact (sum_eq_sum_iff_of_le fun i _ => hmax _ (hx i)).1 h1 i (mem_univ _)

/-- A sufficient condition for unique decompositions: the maximisers of `w` have the form
`P + τ (P₁ - P)` with parameters `τ` in a set in which `1` has only the trivial decomposition. -/
theorem isRigid_of_line {D : Set (T → ℕ)} {w : T → ℝ} {P P₁ : T → ℕ} (hP : P ∈ D) (hP₁ : P₁ ∈ D)
    (hmax : ∀ Q ∈ D, ev w Q ≤ ev w P) (heq : ev w P₁ = ev w P) (hne : P₁ ≠ P) {n : ℕ} (S : Set ℝ)
    (hS : ∀ τ ∈ S, 0 ≤ τ)
    (hface : ∀ Q ∈ D, ev w Q = ev w P → ∃ τ ∈ S, ∀ t, (Q t : ℝ) = P t + τ * (P₁ t - P t))
    (huniq : ∀ τ : Fin n → ℝ, (∀ i, τ i ∈ S) → ∑ i, τ i = 1 → ∃ j, ∀ i, i ≠ j → τ i = 0) :
    IsRigid D n P P₁ := by
  obtain ⟨t₀, ht₀⟩ : ∃ t, P₁ t ≠ P t := by
    by_contra h; push Not at h; exact hne (funext h)
  have hδ : (P₁ t₀ - P t₀ : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht₀)
  have back : ∀ {Q : T → ℕ} {τ : ℝ}, (∀ t, (Q t : ℝ) = P t + τ * (P₁ t - P t)) → τ = 0 → Q = P := by
    rintro Q τ h rfl; funext t; have := h t; rw [zero_mul, add_zero] at this; exact_mod_cast this
  refine ⟨hP, hP₁, fun x hx hs => ?_, fun x hx hs => ?_⟩
  · have h1 : ∑ i, ev w (x i) = n * ev w P := by
      rw [sum_ev, ev, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hs]; push_cast; ring
    choose τ hτS hτ using fun i => hface (x i) (hx i) (ev_eq_of_sum hmax hx h1 i)
    have h2 : (∑ i, τ i) * (P₁ t₀ - P t₀ : ℝ) = 0 := by
      have h3 : ((∑ i, x i t₀ : ℕ) : ℝ) = n * P t₀ := by rw [hs]; push_cast; rfl
      rw [Nat.cast_sum, sum_congr rfl fun i _ => hτ i t₀, sum_add_distrib, ← sum_mul] at h3
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      linarith
    have h3 := (mul_eq_zero.1 h2).resolve_right hδ
    intro i
    exact back (hτ i) ((sum_eq_zero_iff_of_nonneg fun i _ => hS _ (hτS i)).1 h3 i (mem_univ _))
  · have hs' : ∀ t, ((∑ i, x i t : ℕ) : ℝ) = n * P t + P₁ t - P t := by
      intro t; have := hs t; have h' : ((∑ i, x i t + P t : ℕ) : ℝ) = (n * P t + P₁ t : ℕ) := by rw [this]
      push_cast at h' ⊢; linarith
    have h1 : ∑ i, ev w (x i) = n * ev w P := by
      have h4 : ∑ t, w t * (n * P t + P₁ t - P t : ℝ) = n * ev w P + ev w P₁ - ev w P := by
        unfold ev; rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by ring
      rw [sum_ev, sum_congr rfl fun t _ => by rw [hs' t], h4, heq]; ring
    choose τ hτS hτ using fun i => hface (x i) (hx i) (ev_eq_of_sum hmax hx h1 i)
    have h2 : (∑ i, τ i - 1) * (P₁ t₀ - P t₀ : ℝ) = 0 := by
      have h3 := hs' t₀
      rw [Nat.cast_sum, sum_congr rfl fun i _ => hτ i t₀, sum_add_distrib, ← sum_mul] at h3
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      linarith
    obtain ⟨j, hj⟩ := huniq τ hτS (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hδ))
    exact ⟨j, fun i hi => back (hτ i) (hj i hi)⟩

/-- In `{0} ∪ [1, ∞)` the number one has only the trivial decomposition. -/
theorem uniq_zero_one {n : ℕ} (τ : Fin n → ℝ) (h : ∀ i, τ i = 0 ∨ 1 ≤ τ i) (hs : ∑ i, τ i = 1) :
    ∃ j, ∀ i, i ≠ j → τ i = 0 := by
  have h0 : ∀ i, 0 ≤ τ i := fun i => by rcases h i with h | h <;> linarith
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ τ j := by
    by_contra hc; push Not at hc
    have : ∑ i, τ i = 0 := sum_eq_zero fun i _ => (h i).resolve_right (not_le.2 (hc i))
    linarith
  refine ⟨j, fun i hi => ?_⟩
  have h1 := add_sum_erase univ τ (mem_univ j)
  have h2 : ∑ k ∈ univ.erase j, τ k ≤ 0 := by linarith
  have h3 := single_le_sum (f := τ) (fun k _ => h0 k) (mem_erase.2 ⟨hi, mem_univ i⟩)
  exact le_antisymm (h3.trans h2) (h0 i)

section steps
variable [DecidableEq T]

/-- A transducer with at least three free slots excludes property `K_n`. -/
theorem IsRigid.sum_le {D : Set (T → ℕ)} {n : ℕ} {P P₁ : T → ℕ} (h : IsRigid D n P P₁)
    (hK : KonigN D n) (hD : IsLowerSet D) (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n) :
    ∑ t, ((P₁ t - P t) + (P t - P₁ t)) ≤ 2 := by
  by_contra hc
  have h1 : 2 < Fintype.card (FreeA P P₁ ⊕ FreeB P P₁) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← sum_add_distrib]; omega
  obtain ⟨α, β, γ, h2, h3, h4⟩ := Fintype.two_lt_card_iff.1 h1
  exact h.not_konigN hD hfin hunit hn α β γ h2 h3 h4 hK

/-- Every rigid pair is close together. This follows from `K_n` (`KonigN.rigidBound`) and is all that the
geometric part of Theorem 15 uses. -/
def RigidBound (D : Set (T → ℕ)) (n : ℕ) : Prop :=
  ∀ P P₁, IsRigid D n P P₁ → ∑ t, ((P₁ t - P t) + (P t - P₁ t)) ≤ 2

theorem KonigN.rigidBound {D : Set (T → ℕ)} {n : ℕ} (hK : KonigN D n) (hD : IsLowerSet D) (hfin : D.Finite)
    (hunit : ∀ t, Pi.single t 1 ∈ D) (hn : 2 ≤ n) : RigidBound D n :=
  fun _ _ h => h.sum_le hK hD hfin hunit hn

/-- The steps allowed between consecutive points: `±e_t` and `e_s - e_t` with `s ≠ t`. -/
def Step (x y : T → ℕ) : Prop :=
  (∃ t, y = x + Pi.single t 1) ∨ (∃ t, x = y + Pi.single t 1) ∨
    ∃ s t, s ≠ t ∧ y + Pi.single t 1 = x + Pi.single s 1

omit [Fintype T] in
theorem Step.symm {x y : T → ℕ} (h : Step x y) : Step y x := by
  rcases h with h | h | ⟨s, t, h, h'⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨t, s, h.symm, h'.symm⟩)

omit [DecidableEq T] in
theorem eq_zero_of_sum {x : T → ℕ} (h : ∑ t, x t = 0) : x = 0 :=
  funext fun t => sum_eq_zero_iff.1 h t (mem_univ _)

theorem exists_single {x : T → ℕ} {k : ℕ} (h : ∑ t, x t = k + 1) :
    ∃ (t : T) (y : T → ℕ), x = y + Pi.single t 1 ∧ ∑ t, y t = k := by
  obtain ⟨t, _, ht⟩ : ∃ t ∈ univ, x t ≠ 0 := by
    by_contra hc; push Not at hc; rw [sum_eq_zero hc] at h; omega
  have h1 : x = (fun s => x s - (Pi.single t 1 : T → ℕ) s) + Pi.single t 1 := by
    funext s
    by_cases hs : s = t
    · subst hs; simp only [Pi.add_apply, Pi.single_eq_same]; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hs]; omega
  refine ⟨t, _, h1, ?_⟩
  have h2 : ∑ s, x s = ∑ s, (x s - (Pi.single t 1 : T → ℕ) s) + ∑ s, (Pi.single t 1 : T → ℕ) s := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => congrFun h1 s
  rw [sum_pi_single'] at h2
  simp only [mem_univ, ite_true] at h2
  omega

/-- Lemma 10.3(b): two units of one sign do not occur at an end of an edge. -/
private theorem not_two {D : Set (T → ℕ)} {w : T → ℝ} {P P₁ : T → ℕ}
    (hmax : ∀ Q ∈ D, ev w Q ≤ ev w P) (heq : ev w P₁ = ev w P)
    (hface : ∀ Q ∈ D, ev w Q = ev w P → ∃ τ : ℝ, (τ = 0 ∨ 1 ≤ τ) ∧ ∀ t, (Q t : ℝ) = P t + τ * (P₁ t - P t))
    {X Y : T → ℕ} (hX : X ∈ D) (hY : Y ∈ D) {s t : T} (σ : ℝ) (hσ : σ ≠ 0)
    (hXs : ∀ u, (X u : ℝ) = P u + σ * (Pi.single s 1 : T → ℕ) u)
    (hYs : ∀ u, (Y u : ℝ) = P u + σ * (Pi.single t 1 : T → ℕ) u)
    (h : ∀ u, (P₁ u : ℝ) = P u + σ * ((Pi.single s 1 : T → ℕ) u + (Pi.single t 1 : T → ℕ) u)) : False := by
  have eX : ev w X = ev w P + σ * ev w (Pi.single s 1) := by
    unfold ev; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by rw [hXs]; ring
  have eY : ev w Y = ev w P + σ * ev w (Pi.single t 1) := by
    unfold ev; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun u _ => by rw [hYs]; ring
  have eP : ev w P₁ = ev w P + σ * ev w (Pi.single s 1) + σ * ev w (Pi.single t 1) := by
    unfold ev; rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by rw [h]; ring
  have h1 := hmax X hX
  have h2 := hmax Y hY
  obtain ⟨τ, hτ, hτ'⟩ := hface X hX (by linarith)
  have h3 : σ * 1 = τ * (σ * 2) := by
    have h4 : ∑ u, ((X u : ℝ) - P u) = ∑ u, τ * (P₁ u - P u) := sum_congr rfl fun u _ => by rw [hτ' u]; ring
    have one : ∀ v : T, ∑ u, (((Pi.single v 1 : T → ℕ) u : ℕ) : ℝ) = 1 := by
      intro v; rw [← Nat.cast_sum, sum_pi_single']; simp
    have h5 : ∑ u, ((X u : ℝ) - P u) = σ * 1 := by
      rw [← one s, mul_sum]; exact sum_congr rfl fun u _ => by rw [hXs u]; ring
    have h6 : ∑ u, τ * ((P₁ u : ℝ) - P u) = τ * (σ * 2) := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this]
      nth_rewrite 1 [← one s]
      rw [← one t, ← sum_add_distrib, mul_sum, mul_sum]
      exact sum_congr rfl fun u _ => by rw [h u]; ring
    rw [← h5, ← h6, h4]
  have h4 : σ * (1 - 2 * τ) = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_left hσ
  rcases hτ with h | h <;> linarith

/-- Theorem 15, first steps: the step from an end `P` of an edge to the nearest point `P₁` of `D` on that
edge is `±e_t` or `e_s - e_t`. -/
theorem step_of_end {D : Set (T → ℕ)} {n : ℕ} (hK : RigidBound D n) (hD : IsLowerSet D) {w : T → ℝ} {P P₁ : T → ℕ} (hP : P ∈ D) (hP₁ : P₁ ∈ D)
    (hmax : ∀ Q ∈ D, ev w Q ≤ ev w P) (heq : ev w P₁ = ev w P) (hne : P₁ ≠ P)
    (hface : ∀ Q ∈ D, ev w Q = ev w P → ∃ τ : ℝ, (τ = 0 ∨ 1 ≤ τ) ∧ ∀ t, (Q t : ℝ) = P t + τ * (P₁ t - P t)) :
    Step P P₁ := by
  have hR : IsRigid D n P P₁ := isRigid_of_line hP hP₁ hmax heq hne {τ | τ = 0 ∨ 1 ≤ τ}
    (fun τ h => by rcases h with h | h <;> linarith) hface uniq_zero_one
  have hsum := hK _ _ hR
  rw [sum_add_distrib] at hsum
  have hsplit : ∀ {A B : T → ℕ}, (fun t => P₁ t - P t) = A → (fun t => P t - P₁ t) = B → P₁ + B = P + A := by
    rintro A B rfl rfl; funext t; simp only [Pi.add_apply]; omega
  rcases hA : ∑ t, (P₁ t - P t) with _ | _ | _ | k
  · rcases hB : ∑ t, (P t - P₁ t) with _ | _ | _ | k
    · refine absurd ?_ hne
      have := hsplit (eq_zero_of_sum hA) (eq_zero_of_sum hB)
      simpa using this
    · obtain ⟨t, y, h1, h2⟩ := exists_single hB
      rw [eq_zero_of_sum h2, zero_add] at h1
      have := hsplit (eq_zero_of_sum hA) h1
      exact .inr (.inl ⟨t, by simpa using this.symm⟩)
    · exfalso
      obtain ⟨t, y, h1, h2⟩ := exists_single hB
      obtain ⟨s, z, h3, h4⟩ := exists_single h2
      rw [eq_zero_of_sum h4, zero_add] at h3
      subst h3
      have h5 : P₁ + (Pi.single s 1 + Pi.single t 1) = P := by
        simpa using hsplit (eq_zero_of_sum hA) h1
      refine not_two hmax heq hface (X := P₁ + Pi.single t 1) (Y := P₁ + Pi.single s 1) (s := s) (t := t)
        (hD ?_ hP) (hD ?_ hP) (-1) (by norm_num) ?_ ?_ ?_
      · rw [← h5]; exact fun u => by simp only [Pi.add_apply]; omega
      · rw [← h5]; exact fun u => by simp only [Pi.add_apply]; omega
      · intro u; rw [← h5]; simp only [Pi.add_apply]; push_cast; ring
      · intro u; rw [← h5]; simp only [Pi.add_apply]; push_cast; ring
      · intro u; rw [← h5]; simp only [Pi.add_apply]; push_cast; ring
    · omega
  · rcases hB : ∑ t, (P t - P₁ t) with _ | _ | k
    · obtain ⟨t, y, h1, h2⟩ := exists_single hA
      rw [eq_zero_of_sum h2, zero_add] at h1
      have := hsplit h1 (eq_zero_of_sum hB)
      exact .inl ⟨t, by simpa using this⟩
    · obtain ⟨s, y, h1, h2⟩ := exists_single hA
      obtain ⟨t, z, h3, h4⟩ := exists_single hB
      rw [eq_zero_of_sum h2, zero_add] at h1
      rw [eq_zero_of_sum h4, zero_add] at h3
      have h5 := hsplit h1 h3
      refine .inr (.inr ⟨s, t, ?_, h5⟩)
      rintro rfl
      exact hne (add_right_cancel h5)
    · omega
  · exfalso
    obtain ⟨t, y, h1, h2⟩ := exists_single hA
    obtain ⟨s, z, h3, h4⟩ := exists_single h2
    rw [eq_zero_of_sum h4, zero_add] at h3
    subst h3
    have h5 : P₁ = P + (Pi.single s 1 + Pi.single t 1) := by
      simpa using hsplit h1 (eq_zero_of_sum (by omega : ∑ t, (P t - P₁ t) = 0))
    refine not_two hmax heq hface (X := P + Pi.single s 1) (Y := P + Pi.single t 1) (s := s) (t := t)
      (hD ?_ hP₁) (hD ?_ hP₁) 1 (by norm_num) ?_ ?_ ?_
    · rw [h5]; exact fun u => by simp only [Pi.add_apply]; omega
    · rw [h5]; exact fun u => by simp only [Pi.add_apply]; omega
    · intro u; simp only [Pi.add_apply]; push_cast; ring
    · intro u; simp only [Pi.add_apply]; push_cast; ring
    · intro u; rw [h5]; simp only [Pi.add_apply]; push_cast; ring
  · omega

end steps

end Trailcore
