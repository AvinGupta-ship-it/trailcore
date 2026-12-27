import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Separated families that meet every pairing

The combinatorial claim in the proof of Theorem 8: for every `d` and all large `r` there is a family of
`r`-subsets of a set with `2r` elements whose members pairwise differ in at least `2d` elements and
which contains a transversal of every pairing. The proof counts functions into a finite set.
-/

namespace Trailcore

section counting
variable {U : Type*} [Fintype U] [DecidableEq U] {m : ℕ}

/-- Membership does not depend on the coordinate `x`. -/
def IndepAt (A : Finset (U → Fin m)) (x : U) : Prop :=
  ∀ w a, w ∈ A ↔ Function.update w x a ∈ A

omit [Fintype U] in
theorem card_filter_zero (hm : 0 < m) {A : Finset (U → Fin m)} {x : U} (hA : IndepAt A x) :
    (A.filter fun w => w x = ⟨0, hm⟩).card * m = A.card := by
  have h : ((A.filter fun w => w x = ⟨0, hm⟩) ×ˢ (Finset.univ : Finset (Fin m))).card = A.card := by
    refine Finset.card_bij (fun p _ => Function.update p.1 x p.2) ?_ ?_ ?_
    · rintro ⟨w, a⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true] at h
      exact (hA w a).1 h.1
    · rintro ⟨w, a⟩ h ⟨w', a'⟩ h' e
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true] at h h' e
      have h1 : a = a' := by have := congrFun e x; simpa using this
      have h2 : w = w' := by
        funext y
        by_cases hy : y = x
        · subst hy; rw [h.2, h'.2]
        · have := congrFun e y; simpa [Function.update_of_ne hy] using this
      rw [h1, h2]
    · intro w hw
      refine ⟨(Function.update w x ⟨0, hm⟩, w x), ?_, by simp⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true,
        Function.update_self]
      exact (hA w _).1 hw
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The event that `x` is chosen and no other element of `N x` is chosen. -/
def Hit (N : U → Finset U) (hm : 0 < m) (x : U) (w : U → Fin m) : Prop :=
  w x = ⟨0, hm⟩ ∧ ∀ y ∈ N x, y ≠ x → w y ≠ ⟨0, hm⟩

open Classical in
/-- One step: among the functions in a set independent of the coordinates near `x`, at least the
fraction `1/(2m)` satisfies the event at `x`. -/
theorem card_not_hit (N : U → Finset U) (hm : 0 < m) {A : Finset (U → Fin m)} {x : U}
    (hx : x ∈ N x) (hA : ∀ y ∈ N x, IndepAt A y) (hN : 2 * (N x).card ≤ m) :
    (A.filter fun w => ¬ Hit N hm x w).card * (2 * m) ≤ A.card * (2 * m - 1) := by
  set A₀ := A.filter fun w => w x = ⟨0, hm⟩ with hA₀
  have h1 : A₀.card * m = A.card := card_filter_zero hm (hA x hx)
  -- functions that also choose `y`
  have h2 : ∀ y ∈ N x, y ≠ x → (A₀.filter fun w => w y = ⟨0, hm⟩).card * m = A₀.card := by
    intro y hy hne
    refine card_filter_zero hm fun w a => ?_
    rw [hA₀, Finset.mem_filter, Finset.mem_filter, ← hA y hy w a, Function.update_of_ne hne.symm]
  have h3 : A₀ ⊆ (A.filter fun w => Hit N hm x w) ∪
      ((N x).erase x).biUnion fun y => A₀.filter fun w => w y = ⟨0, hm⟩ := by
    intro w hw
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases h : ∃ y ∈ N x, y ≠ x ∧ w y = ⟨0, hm⟩
    · obtain ⟨y, hy, hne, h0⟩ := h
      exact .inr ⟨y, Finset.mem_erase.2 ⟨hne, hy⟩, Finset.mem_filter.2 ⟨hw, h0⟩⟩
    · push Not at h
      exact .inl (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2, h⟩)
  have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
  have h5 : (((N x).erase x).biUnion fun y => A₀.filter fun w => w y = ⟨0, hm⟩).card * m ≤
      (N x).card * A₀.card := by
    calc _ ≤ (∑ y ∈ (N x).erase x, (A₀.filter fun w => w y = ⟨0, hm⟩).card) * m :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ y ∈ (N x).erase x, A₀.card := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun y hy =>
            h2 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
      _ = ((N x).erase x).card * A₀.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
  have h6 : (A.filter fun w => Hit N hm x w).card + (A.filter fun w => ¬ Hit N hm x w).card = A.card :=
    Finset.card_filter_add_card_filter_not _
  set a := (A.filter fun w => Hit N hm x w).card
  set b := (A.filter fun w => ¬ Hit N hm x w).card
  set c := (((N x).erase x).biUnion fun y => A₀.filter fun w => w y = ⟨0, hm⟩).card
  -- `2 c ≤ |A₀|`, hence `|A₀| ≤ 2 a`
  have h7 : 2 * c ≤ A₀.card := by
    have : 2 * c * m ≤ A₀.card * m := by
      calc 2 * c * m = 2 * (c * m) := by ring
        _ ≤ 2 * ((N x).card * A₀.card) := Nat.mul_le_mul_left _ h5
        _ = 2 * (N x).card * A₀.card := by ring
        _ ≤ m * A₀.card := Nat.mul_le_mul_right _ hN
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hm
  have h8 : A₀.card ≤ 2 * a := by omega
  have h9 : A.card ≤ 2 * m * a := by
    rw [← h1]; calc _ ≤ 2 * a * m := Nat.mul_le_mul_right _ h8
      _ = _ := by ring
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk] at h9 ⊢
  rw [Nat.add_sub_cancel]
  have : b * (k + 1) + (k + 1) * a = A.card * (k + 1) := by rw [← h6]; ring
  nlinarith

open Classical in
/-- Functions that miss the event at all points of a family with disjoint neighbourhoods. -/
theorem card_all_missed (N : U → Finset U) (hm : 0 < m) (hx : ∀ x, x ∈ N x)
    (hN : ∀ x, 2 * (N x).card ≤ m) (F : Finset U)
    (hF : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (N x) (N y)) :
    ((Finset.univ : Finset (U → Fin m)).filter fun w => ∀ x ∈ F, ¬ Hit N hm x w).card * (2 * m) ^ F.card ≤
      m ^ Fintype.card U * (2 * m - 1) ^ F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert x F hxF ih =>
    have ih := ih fun y hy z hz => hF y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
    set A := (Finset.univ : Finset (U → Fin m)).filter fun w => ∀ x ∈ F, ¬ Hit N hm x w with hA
    have e : ((Finset.univ : Finset (U → Fin m)).filter fun w => ∀ y ∈ insert x F, ¬ Hit N hm y w) =
        A.filter fun w => ¬ Hit N hm x w := by
      ext w; simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]; tauto
    have hind : ∀ y ∈ N x, IndepAt A y := by
      intro y hy w a
      simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall₂_congr fun z hz => not_congr ?_
      have hd : y ∉ N z := by
        have := hF x (Finset.mem_insert_self _ _) z (Finset.mem_insert_of_mem hz)
          (fun e => hxF (e ▸ hz))
        exact Finset.disjoint_left.1 this hy
      have hyz : z ≠ y := fun e => hd (e ▸ hx z)
      unfold Hit
      rw [Function.update_of_ne hyz]
      refine and_congr_right fun _ => forall₂_congr fun u hu => ?_
      have huy : u ≠ y := fun e => hd (e ▸ hu)
      rw [Function.update_of_ne huy]
    have h1 := card_not_hit N hm (hx x) hind (hN x)
    rw [e, Finset.card_insert_of_notMem hxF, pow_succ, pow_succ]
    calc _ = (A.filter fun w => ¬ Hit N hm x w).card * (2 * m) * (2 * m) ^ F.card := by ring
      _ ≤ A.card * (2 * m - 1) * (2 * m) ^ F.card := Nat.mul_le_mul_right _ h1
      _ = A.card * (2 * m) ^ F.card * (2 * m - 1) := by ring
      _ ≤ m ^ Fintype.card U * (2 * m - 1) ^ F.card * (2 * m - 1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

end counting

section claim
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The sets that differ from `X` in at most `k` elements. -/
def ball (k : ℕ) (X : Finset α) : Finset (Finset α) :=
  Finset.univ.filter fun Y => (symmDiff X Y).card ≤ k

theorem mem_ball {k : ℕ} {X Y : Finset α} : Y ∈ ball k X ↔ (symmDiff X Y).card ≤ k := by simp [ball]

theorem card_ball_le (k : ℕ) (X : Finset α) : (ball k X).card ≤ (Fintype.card α + 1) ^ k := by
  classical
  -- a set with at most `k` elements is the range of a function from `Fin k` to `Option α`
  have h : ball k X ⊆ (Finset.univ : Finset (Fin k → Option α)).image fun f =>
      symmDiff X (Finset.univ.filter fun x => ∃ i, f i = some x) := by
    intro Y hY
    rw [mem_ball] at hY
    set D := symmDiff X Y with hD
    let e := D.equivFin
    refine Finset.mem_image.2 ⟨fun i => if h : (i : ℕ) < D.card then some (e.symm ⟨i, h⟩) else none,
      Finset.mem_univ _, ?_⟩
    have : (Finset.univ.filter fun x => ∃ i : Fin k,
        (if h : (i : ℕ) < D.card then some ((e.symm ⟨i, h⟩ : D) : α) else none) = some x) = D := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi with h
        rw [← Option.some.inj hi]; exact (e.symm ⟨i, h⟩).2
      · intro hx
        have h1 := (e ⟨x, hx⟩).2
        refine ⟨⟨e ⟨x, hx⟩, h1.trans_le hY⟩, ?_⟩
        simp only [h1, dite_true, Fin.eta, Equiv.symm_apply_apply]
    rw [this, hD, symmDiff_symmDiff_cancel_left]
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]

/-- A pairing: an involution without fixed points. -/
def IsPairing (σ : α → α) : Prop := (∀ p, σ (σ p) = p) ∧ ∀ p, σ p ≠ p

/-- Transversals of a pairing contain exactly one element of every pair. -/
def IsTransversal (σ : α → α) (X : Finset α) : Prop := ∀ p, (p ∈ X ↔ σ p ∉ X)

theorem IsTransversal.card {σ : α → α} (hσ : IsPairing σ) {X : Finset α} (hX : IsTransversal σ X) :
    2 * X.card = Fintype.card α := by
  have h1 : X.card = Xᶜ.card := by
    refine Finset.card_bij (fun p _ => σ p) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_compl]; exact (hX p).1 hp
    · intro p _ q _ h; rw [← hσ.1 p, h, hσ.1]
    · intro p hp
      rw [Finset.mem_compl] at hp
      refine ⟨σ p, ?_, hσ.1 p⟩
      have := hX p; tauto
  have h2 := Finset.card_add_card_compl X
  omega

open Classical in
/-- A pairing of `2r` elements has at least `2 ^ r` transversals. -/
theorem two_pow_le_card_transversals {r : ℕ} (hα : Fintype.card α = 2 * r) {σ : α → α}
    (hσ : IsPairing σ) : 2 ^ r ≤ (Finset.univ.filter (IsTransversal σ)).card := by
  -- representatives of the pairs with respect to some numbering
  let e := Fintype.equivFin α
  let R : Finset α := Finset.univ.filter fun p => e p < e (σ p)
  have hR : IsTransversal σ R := by
    intro p
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, hσ.1, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h fun h' => hσ.2 p (e.injective h').symm⟩
  have hRc : R.card = r := by have := hR.card hσ; omega
  rw [← hRc, ← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun B => B ∪ (R \ B).image σ) ?_ ?_
  · intro B hB
    have hB := Finset.mem_powerset.1 (Finset.mem_coe.1 hB)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun p => ?_⟩)
    have him : ∀ q, q ∈ (R \ B).image σ ↔ σ q ∈ R \ B := by
      intro q; rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hσ.1]
      · intro h; exact ⟨σ q, h, hσ.1 q⟩
    have h1 := hR p
    have h2 := @hB p
    have h3 := @hB (σ p)
    simp only [Finset.mem_union, him, hσ.1, Finset.mem_sdiff]; tauto
  · intro B hB B' hB' h
    have hB := Finset.mem_powerset.1 (Finset.mem_coe.1 hB)
    have hB' := Finset.mem_powerset.1 (Finset.mem_coe.1 hB')
    have key : ∀ C ⊆ R, ∀ p, p ∈ C ↔ p ∈ R ∧ p ∈ C ∪ (R \ C).image σ := by
      intro C hC p
      rw [Finset.mem_union, Finset.mem_image]
      constructor
      · intro h; exact ⟨hC h, .inl h⟩
      · rintro ⟨h1, h2 | ⟨x, hx, rfl⟩⟩
        · exact h2
        · exact absurd h1 ((hR x).1 (Finset.mem_sdiff.1 hx).1)
    ext p
    rw [key B hB, key B' hB']
    have := Finset.ext_iff.1 h p
    simp only at this
    rw [this]

open Classical in
/-- A large set of transversals with pairwise distance more than `k`. -/
theorem exists_separated {r : ℕ} (hα : Fintype.card α = 2 * r) {σ : α → α} (hσ : IsPairing σ) (k : ℕ) :
    ∃ F : Finset (Finset α), (∀ X ∈ F, IsTransversal σ X) ∧
      (∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → k < (symmDiff X Y).card) ∧ 2 ^ r ≤ F.card * (2 * r + 1) ^ k := by
  let 𝒯 := Finset.univ.filter (IsTransversal σ)
  let 𝒮 := 𝒯.powerset.filter fun F => ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → k < (symmDiff X Y).card
  obtain ⟨F, hF, hmax⟩ := 𝒮.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hF1, hF2⟩ := Finset.mem_filter.1 hF
  rw [Finset.mem_powerset] at hF1
  refine ⟨F, fun X hX => (Finset.mem_filter.1 (hF1 hX)).2, hF2, ?_⟩
  have hcov : 𝒯 ⊆ F.biUnion (ball k) := by
    intro Y hY
    by_contra hcon
    simp only [Finset.mem_biUnion, mem_ball, not_exists, not_and, not_le] at hcon
    have hYF : Y ∉ F := fun h => by have := hcon Y h; simp at this
    have hin : insert Y F ∈ 𝒮 := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hY hF1), ?_⟩
      intro A hA B hB hne
      rcases Finset.mem_insert.1 hA with e1 | hA' <;> rcases Finset.mem_insert.1 hB with e2 | hB'
      · exact absurd (e1.trans e2.symm) hne
      · rw [e1, symmDiff_comm]; exact hcon B hB'
      · rw [e2]; exact hcon A hA'
      · exact hF2 A hA' B hB' hne
    have := hmax _ hin
    rw [Finset.card_insert_of_notMem hYF] at this
    omega
  calc 2 ^ r ≤ 𝒯.card := two_pow_le_card_transversals hα hσ
    _ ≤ (F.biUnion (ball k)).card := Finset.card_le_card hcov
    _ ≤ ∑ X ∈ F, (ball k X).card := Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ F, (2 * r + 1) ^ k := Finset.sum_le_sum fun X _ => by rw [← hα]; exact card_ball_le k X
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- For every `k`, eventually `2 ^ r` exceeds `4 (2r + 1) ^ k`. -/
theorem eventually_large (k : ℕ) : ∃ r₀, ∀ r ≥ r₀, 4 * (2 * r + 1) ^ k < 2 ^ r := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have h3 : (0 : ℝ) < 1 / (4 * 3 ^ k) := by positivity
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds h3))
  refine ⟨max r₀ 1, fun r hr => ?_⟩
  have h1 := hr₀ r (le_trans (le_max_left _ _) hr)
  have h2 : 1 ≤ r := le_trans (le_max_right _ _) hr
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h1
  have h4 : (r ^ k * (4 * 3 ^ k) : ℕ) < 2 ^ r := by exact_mod_cast h1
  calc 4 * (2 * r + 1) ^ k ≤ 4 * (3 * r) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = r ^ k * (4 * 3 ^ k) := by rw [mul_pow]; ring
    _ < _ := h4

open Classical in
/-- **The claim in the proof of Theorem 8.** For all large `r` some family of `r`-subsets of a set with
`2r` elements has pairwise differences larger than `2d` and contains a transversal of every pairing. -/
theorem exists_hitting (d : ℕ) : ∃ r₀, ∀ r ≥ r₀, ∃ H : Finset (Finset (Fin (2 * r))),
    (∀ X ∈ H, X.card = r) ∧ (∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → 2 * d < (symmDiff X Y).card) ∧
      ∀ σ : Fin (2 * r) → Fin (2 * r), IsPairing σ → ∃ X ∈ H, IsTransversal σ X := by
  obtain ⟨r₀, hr₀⟩ := eventually_large (6 * d + 2)
  refine ⟨max r₀ 1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
  have hlarge := hr₀ r (le_trans (le_max_left _ _) hr)
  have hα : Fintype.card (Fin (2 * r)) = 2 * r := Fintype.card_fin _
  set Δ := (2 * r + 1) ^ (2 * d) with hΔ
  have hΔpos : 0 < Δ := by positivity
  set m := 2 * Δ with hmdef
  have hm : 0 < m := by omega
  let N : Finset (Fin (2 * r)) → Finset (Finset (Fin (2 * r))) := ball (2 * d)
  have hNx : ∀ X, X ∈ N X := fun X => by simp [N, mem_ball]
  have hNc : ∀ X, 2 * (N X).card ≤ m := fun X => by
    have := card_ball_le (2 * d) X
    rw [hα] at this
    exact Nat.mul_le_mul_left 2 this
  choose! F hF1 hF2 hF3 using fun (σ : Fin (2 * r) → Fin (2 * r)) (hσ : IsPairing σ) =>
    exists_separated hα hσ (4 * d)
  set u := Fintype.card (Finset (Fin (2 * r))) with hu
  let P : Finset (Fin (2 * r) → Fin (2 * r)) := Finset.univ.filter IsPairing
  let bad : (Fin (2 * r) → Fin (2 * r)) → Finset (Finset (Fin (2 * r)) → Fin m) := fun σ =>
    Finset.univ.filter fun w => ∀ X ∈ F σ, ¬ Hit N hm X w
  -- the bad functions for one pairing
  have hbad : ∀ σ ∈ P, ((bad σ).card : ℝ) * (2 * r) ^ (2 * r) < m ^ u := by
    intro σ hσ
    have hσ := (Finset.mem_filter.1 hσ).2
    have h1 := card_all_missed N hm hNx hNc (F σ) (by
      intro X hX Y hY hne
      rw [Finset.disjoint_left]
      intro Z hZ hZ'
      have a1 := mem_ball.1 hZ
      have a2 := mem_ball.1 hZ'
      have a3 := hF2 σ hσ X hX Y hY hne
      have a4 : symmDiff X Y ⊆ symmDiff X Z ∪ symmDiff Y Z := by
        intro x hx; simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto
      have a5 := (Finset.card_le_card a4).trans (Finset.card_union_le _ _)
      omega)
    set t := (F σ).card with ht
    have h2 : 2 * m * (2 * r) ^ 2 < t := by
      have e1 := hF3 σ hσ
      rw [← ht] at e1
      by_contra hcon
      push Not at hcon
      have e2 : t * (2 * r + 1) ^ (4 * d) ≤ 4 * (2 * r + 1) ^ (6 * d + 2) := by
        calc _ ≤ 2 * m * (2 * r) ^ 2 * (2 * r + 1) ^ (4 * d) := Nat.mul_le_mul_right _ hcon
          _ ≤ 2 * m * (2 * r + 1) ^ 2 * (2 * r + 1) ^ (4 * d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = _ := by rw [hmdef, hΔ]; ring
      omega
    have h3 : ((bad σ).card : ℝ) * (2 * m) ^ t ≤ m ^ u * (2 * m - 1) ^ t := by
      have : (((bad σ).card * (2 * m) ^ t : ℕ) : ℝ) ≤ ((m ^ u * (2 * m - 1) ^ t : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast [Nat.cast_sub (show 1 ≤ 2 * m by omega)] at this
      exact this
    have hmR : (0 : ℝ) < 2 * m := by positivity
    have h4 : ((bad σ).card : ℝ) ≤ m ^ u * Real.exp (-(t / (2 * m))) := by
      have e1 : ((2 * m - 1 : ℝ) / (2 * m)) ^ t ≤ Real.exp (-(t / (2 * m))) := by
        have e2 : (2 * m - 1 : ℝ) / (2 * m) ≤ Real.exp (-(1 / (2 * m))) := by
          have := Real.add_one_le_exp (-(1 / (2 * m : ℝ)))
          calc _ = -(1 / (2 * m : ℝ)) + 1 := by field_simp; ring
            _ ≤ _ := this
        have e3 : (0 : ℝ) ≤ (2 * m - 1 : ℝ) / (2 * m) := by
          apply div_nonneg _ hmR.le
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        calc _ ≤ Real.exp (-(1 / (2 * m))) ^ t := pow_le_pow_left₀ e3 e2 t
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
      calc ((bad σ).card : ℝ) = (bad σ).card * (2 * m) ^ t / (2 * m) ^ t := by field_simp
        _ ≤ m ^ u * (2 * m - 1) ^ t / (2 * m) ^ t := by gcongr
        _ = m ^ u * ((2 * m - 1 : ℝ) / (2 * m)) ^ t := by rw [div_pow]; ring
        _ ≤ _ := by gcongr
    have h5 : ((2 * r : ℝ)) ^ (2 * r) * Real.exp (-(t / (2 * m))) < 1 := by
      have e1 : ((2 * r : ℝ)) ^ (2 * r) ≤ Real.exp ((2 * r) ^ 2) := by
        have : (2 * r : ℝ) ≤ Real.exp (2 * r) := by
          have := Real.add_one_le_exp (2 * r : ℝ); linarith
        calc _ ≤ Real.exp (2 * r) ^ (2 * r) := pow_le_pow_left₀ (by positivity) this _
          _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have e2 : ((2 * r) ^ 2 : ℝ) < t / (2 * m) := by
        rw [lt_div_iff₀ hmR]
        have : ((2 * m * (2 * r) ^ 2 : ℕ) : ℝ) < t := by exact_mod_cast h2
        push_cast at this; linarith
      calc _ ≤ Real.exp ((2 * r) ^ 2) * Real.exp (-(t / (2 * m))) := by gcongr
        _ = Real.exp ((2 * r) ^ 2 - t / (2 * m)) := by rw [← Real.exp_add]; ring_nf
        _ < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hpos : (0 : ℝ) < m ^ u := by positivity
    calc ((bad σ).card : ℝ) * (2 * r) ^ (2 * r)
        ≤ m ^ u * Real.exp (-(t / (2 * m))) * (2 * r) ^ (2 * r) := by gcongr
      _ = m ^ u * ((2 * r : ℝ) ^ (2 * r) * Real.exp (-(t / (2 * m)))) := by ring
      _ < m ^ u * 1 := by gcongr
      _ = _ := mul_one _
  -- some function is good for every pairing
  obtain ⟨w, hw⟩ : ∃ w, ∀ σ ∈ P, w ∉ bad σ := by
    by_contra hcon
    push Not at hcon
    have h1 : (Finset.univ : Finset (Finset (Fin (2 * r)) → Fin m)) ⊆ P.biUnion bad := by
      intro w _; obtain ⟨σ, hσ, hw⟩ := hcon w; exact Finset.mem_biUnion.2 ⟨σ, hσ, hw⟩
    have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← hu] at h2
    have hPne : P.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h; rw [h, Finset.sum_empty] at h2
      have : 0 < m ^ u := by positivity
      omega
    have hPc : P.card ≤ (2 * r) ^ (2 * r) := by
      have := Finset.card_le_univ P
      rwa [Fintype.card_fun, Fintype.card_fin] at this
    have h3 : ((m : ℝ) ^ u) * (2 * r) ^ (2 * r) < P.card * m ^ u := by
      have h4 : ((m : ℝ) ^ u) ≤ ∑ σ ∈ P, ((bad σ).card : ℝ) := by exact_mod_cast h2
      calc _ ≤ (∑ σ ∈ P, ((bad σ).card : ℝ)) * (2 * r) ^ (2 * r) := by gcongr
        _ = ∑ σ ∈ P, ((bad σ).card : ℝ) * (2 * r) ^ (2 * r) := by rw [Finset.sum_mul]
        _ < ∑ _σ ∈ P, (m : ℝ) ^ u := Finset.sum_lt_sum_of_nonempty hPne hbad
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h5 : (P.card : ℝ) ≤ (2 * r) ^ (2 * r) := by exact_mod_cast hPc
    have hpos : (0 : ℝ) < m ^ u := by positivity
    nlinarith
  refine ⟨Finset.univ.filter fun X => X.card = r ∧ Hit N hm X w, ?_, ?_, ?_⟩
  · intro X hX; exact (Finset.mem_filter.1 hX).2.1
  · intro X hX Y hY hne
    by_contra hcon
    push Not at hcon
    exact (Finset.mem_filter.1 hX).2.2.2 Y (mem_ball.2 hcon) hne.symm (Finset.mem_filter.1 hY).2.2.1
  · intro σ hσ
    have h1 := hw σ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ⟩)
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h1
    obtain ⟨X, hX, hXw⟩ := h1
    have hT := hF1 σ hσ X hX
    refine ⟨X, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hXw⟩, hT⟩
    have := hT.card hσ
    omega

end claim

end Trailcore
