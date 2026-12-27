import Trailcore.TwoTypes
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Lattice.Nat

/-!
# Bin packing

Theorem 10: the sets of weights for which edge colouring of bipartite multigraphs into unit bins has the
Kőnig property.
-/

namespace Trailcore

open Finset

/-- Every colour has total weight at most one at every vertex of one side. -/
def BinColouring {E V : Type} [Finite E] {n : ℕ} (f : E → V) (w : E → ℝ) (c : E → Fin n) : Prop :=
  ∀ v i, ∑ e ∈ cls f c v i, w e ≤ 1

/-- For bipartite multigraphs with edge weights in `W` in which `n` unit bins suffice at every vertex there
is a colouring with `n` colours in which every colour fits into a unit bin at every vertex. -/
def WeightKonig (W : Set ℝ) (n : ℕ) : Prop :=
  ∀ (E L R : Type) [Finite E] [Finite L] [Finite R] (l : E → L) (r : E → R) (w : E → ℝ), (∀ e, w e ∈ W) →
    (∀ v, ∃ c : E → Fin n, ∀ i, ∑ e ∈ cls l c v i, w e ≤ 1) →
    (∀ v, ∃ c : E → Fin n, ∀ i, ∑ e ∈ cls r c v i, w e ≤ 1) →
    ∃ c : E → Fin n, BinColouring l w c ∧ BinColouring r w c

/-- Condition 3 of Theorem 10. -/
def WeightCondition (W : Set ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ((∀ w ∈ W, 1 / (k + 1 : ℝ) < w ∧ w ≤ 1 / k) ∨
    (2 ≤ k ∧ (∀ w ∈ W, 1 / (k + 1 : ℝ) < w ∧ w ≤ 1 / (k - 1)) ∧
      ∀ a ∈ W, ∀ b ∈ W, 1 / (k : ℝ) < a → b ≤ 1 / k → (k - 1) * a + b ≤ 1))

/-- Under the condition a set of weights fits into a bin if and only if it has at most `k` members and at
most `k - 1` members larger than `1/k`. -/
theorem fits_iff {k : ℕ} (hk : 1 ≤ k) {E : Type} (w : E → ℝ)
    (hw : ∀ e, 1 / (k + 1 : ℝ) < w e)
    (h : (∀ e, w e ≤ 1 / k) ∨ (2 ≤ k ∧ (∀ e, w e ≤ 1 / (k - 1)) ∧
      ∀ e e', 1 / (k : ℝ) < w e → w e' ≤ 1 / k → (k - 1) * w e + w e' ≤ 1)) (A : Finset E) :
    ∑ e ∈ A, w e ≤ 1 ↔ cnt (fun e => decide (1 / (k : ℝ) < w e)) A ∈ box (k - 1) k k := by
  classical
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hw0 : ∀ e, 0 < w e := fun e => lt_trans (by positivity) (hw e)
  let H := A.filter fun e => 1 / (k : ℝ) < w e
  let I := A.filter fun e => ¬ 1 / (k : ℝ) < w e
  have hH : cnt (fun e => decide (1 / (k : ℝ) < w e)) A true = #H := by
    unfold cnt; simp only [H]; congr! with e; simp
  have hI : cnt (fun e => decide (1 / (k : ℝ) < w e)) A false = #I := by
    unfold cnt; simp only [I]; congr! with e; simp
  have hsplit : ∑ e ∈ A, w e = ∑ e ∈ H, w e + ∑ e ∈ I, w e := (sum_filter_add_sum_filter_not A _ _).symm
  have hcard : #H + #I = #A := card_filter_add_card_filter_not _
  have mH : ∀ {e}, e ∈ H ↔ e ∈ A ∧ 1 / (k : ℝ) < w e := mem_filter
  have mI : ∀ {e}, e ∈ I ↔ e ∈ A ∧ ¬ 1 / (k : ℝ) < w e := mem_filter
  -- a lower bound for sums
  have low : ∀ (B : Finset E) (x : ℝ), 0 < x → (∀ e ∈ B, 1 / x < w e) → x ≤ #B → 1 < ∑ e ∈ B, w e := by
    intro B x hx hB hc
    have hne : B.Nonempty := card_pos.1 (by exact_mod_cast lt_of_lt_of_le hx hc)
    have h1 : ∑ _e ∈ B, 1 / x < ∑ e ∈ B, w e := sum_lt_sum_of_nonempty hne hB
    rw [sum_const, nsmul_eq_mul, mul_one_div] at h1
    exact lt_of_le_of_lt ((one_le_div₀ hx).2 hc) h1
  constructor
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · rw [hH]; by_contra hc
      have h1 := low H k hk0 (fun e he => (mH.1 he).2) (by exact_mod_cast (by omega : k ≤ #H))
      have h2 : 0 ≤ ∑ e ∈ I, w e := sum_nonneg fun e _ => (hw0 e).le
      linarith
    all_goals
      by_contra hc
      have h1 := low A (k + 1) (by positivity) (fun e _ => hw e) (by exact_mod_cast (by omega : k + 1 ≤ #A))
      linarith
  · rintro ⟨h1, _, h3⟩
    rw [hH] at h1; rw [hH, hI] at h3
    have up : ∀ (B : Finset E) (x : ℝ), (∀ e ∈ B, w e ≤ x) → ∑ e ∈ B, w e ≤ #B * x := by
      intro B x hB; have := sum_le_card_nsmul B w x hB; rwa [nsmul_eq_mul] at this
    have h1' : (#H : ℝ) ≤ k - 1 := by
      have : (#H + 1 : ℕ) ≤ k := by omega
      have : ((#H + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast this
      push_cast at this; linarith
    have h3' : (#H : ℝ) + #I ≤ k := by exact_mod_cast h3
    rcases H.eq_empty_or_nonempty with hHe | hHe
    · have h4 := up I (1 / k) fun e he => not_lt.1 (mI.1 he).2
      have h5 : (#I : ℝ) * (1 / k) ≤ 1 := by
        rw [mul_one_div, div_le_one hk0]; rw [hHe] at h3'; simpa using h3'
      rw [hsplit, hHe, sum_empty]; linarith
    · obtain ⟨a, ha, hamax⟩ := exists_max_image H w hHe
      have ha' := (mH.1 ha).2
      rcases h with h | ⟨h4, h5, h6⟩
      · exact absurd ha' (not_lt.2 (h a))
      · have hk1 : (0 : ℝ) < k - 1 := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast h4
          linarith
        have h7 := up H (w a) hamax
        rcases I.eq_empty_or_nonempty with hIe | hIe
        · have h8 : (#H : ℝ) * w a ≤ 1 := by
            calc (#H : ℝ) * w a ≤ (k - 1) * (1 / (k - 1)) :=
                  mul_le_mul h1' (h5 a) (hw0 a).le hk1.le
              _ = 1 := by field_simp
          rw [hsplit, hIe, sum_empty]; linarith
        · obtain ⟨b, hb, hbmax⟩ := exists_max_image I w hIe
          have hb' := not_lt.1 (mI.1 hb).2
          have h8 := up I (w b) hbmax
          have h9 := h6 a b ha' hb'
          have hab : w b ≤ w a := (hb'.trans_lt ha').le
          have h10 : (#I : ℝ) * w b ≤ (k - #H) * w b := mul_le_mul_of_nonneg_right (by linarith) (hw0 b).le
          have h11 : 0 ≤ (k - 1 - #H : ℝ) * (w a - w b) := mul_nonneg (by linarith) (by linarith)
          rw [hsplit]; nlinarith

/-- Theorem 10, (3) ⇒ (1). -/
theorem WeightCondition.weightKonig {W : Set ℝ} (h : WeightCondition W) (n : ℕ) : WeightKonig W n := by
  classical
  intro E L R _ _ _ l r w hw hl hr
  obtain ⟨k, hk, h⟩ := h
  have hfit := fits_iff hk w (fun e => by
      rcases h with h | h
      · exact (h _ (hw e)).1
      · exact (h.2.1 _ (hw e)).1) (by
      rcases h with h | h
      · exact .inl fun e => (h _ (hw e)).2
      · exact .inr ⟨h.1, fun e => (h.2.1 _ (hw e)).2, fun e e' => h.2.2 _ (hw e) _ (hw e')⟩)
  let G : TypedGraph Bool := ⟨E, L, R, l, r, fun e => decide (1 / (k : ℝ) < w e)⟩
  obtain ⟨c, hcl, hcr⟩ := konigN_box (k - 1) k k n G
    ⟨fun v => (hl v).imp fun c hc i => (hfit _).1 (hc i), fun v => (hr v).imp fun c hc i => (hfit _).1 (hc i)⟩
  exact ⟨c, fun v i => (hfit _).2 (hcl v i), fun v i => (hfit _).2 (hcr v i)⟩

/-- Packings into unit bins with two sizes, as a system of integer vectors. -/
def bins (a b : ℝ) : Set (Bool → ℕ) := {x | x true * a + x false * b ≤ 1}

theorem sum_two {E : Type} (τ : E → Bool) (a b : ℝ) (A : Finset E) :
    ∑ e ∈ A, (if τ e then a else b) = cnt τ A true * a + cnt τ A false * b := by
  classical
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h2 : cnt τ A true = #(A.filter fun e => τ e = true) := by unfold cnt; congr!
  have h3 : cnt τ A false = #(A.filter fun e => ¬ τ e = true) := by unfold cnt; congr! with e; simp
  rw [h2, h3]

theorem WeightKonig.bins {W : Set ℝ} {n : ℕ} (h : WeightKonig W n) {a b : ℝ} (ha : a ∈ W) (hb : b ∈ W) :
    KonigN (bins a b) n := by
  intro G hG
  have key : ∀ A : Finset G.E, ∑ e ∈ A, (if G.type e then a else b) ≤ 1 ↔ cnt G.type A ∈ Trailcore.bins a b :=
    fun A => by rw [sum_two]; rfl
  obtain ⟨c, h1, h2⟩ := h G.E G.L G.R G.left G.right (fun e => if G.type e then a else b)
    (fun e => by split_ifs <;> assumption)
    (fun v => (hG.1 v).imp fun c hc i => (key _).2 (hc i)) (fun v => (hG.2 v).imp fun c hc i => (key _).2 (hc i))
  exact ⟨c, fun v i => (key _).1 (h1 v i), fun v i => (key _).1 (h2 v i)⟩

/-- The number of copies of a weight that fit into a bin. -/
theorem exists_floor {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) : ∃ k : ℕ, 1 ≤ k ∧ k * w ≤ 1 ∧ 1 < (k + 1) * w := by
  refine ⟨⌊1 / w⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.one_le_floor_iff, one_le_div₀ h0]; exact h1
  · have := Nat.floor_le (one_div_pos.2 h0).le
    rwa [le_div_iff₀ h0] at this
  · have := Nat.lt_floor_add_one (1 / w)
    rwa [div_lt_iff₀ h0] at this

theorem bins_isLowerSet {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) : IsLowerSet (bins a b) := by
  intro x y hxy hx
  have h1 : (y true : ℝ) * a ≤ x true * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hxy true) ha0.le
  have h2 : (y false : ℝ) * b ≤ x false * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hxy false) hb0.le
  have h3 : (x true : ℝ) * a + x false * b ≤ 1 := hx
  change (y true : ℝ) * a + y false * b ≤ 1
  linarith

theorem bins_finite {a b : ℝ} (hb0 : 0 < b) (hab : b < a) (hb1 : b ≤ 1) : (bins a b).Finite := by
  obtain ⟨k, _, _, hk'⟩ := exists_floor hb0 hb1
  refine (Set.Finite.pi' fun _ : Bool => Set.finite_Iic k).subset fun x hx => ?_
  have h3 : (x true : ℝ) * a + x false * b ≤ 1 := hx
  have h4 : (x true : ℝ) * b ≤ x true * a := mul_le_mul_of_nonneg_left hab.le (Nat.cast_nonneg _)
  have h5 : (0 : ℝ) ≤ x true * b := by positivity
  have h6 : (0 : ℝ) ≤ x false * b := by positivity
  have aux : ∀ m : ℕ, (m : ℝ) * b ≤ 1 → m ≤ k := by
    intro m hm
    have : (m : ℝ) < k + 1 := lt_of_mul_lt_mul_right (hm.trans_lt hk') hb0.le
    have : m < k + 1 := by exact_mod_cast this
    omega
  intro t; cases t
  · exact aux _ (by linarith)
  · exact aux _ (by linarith)

theorem bins_unit {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) (t : Bool) : Pi.single t 1 ∈ bins a b := by
  cases t
  · change ((Pi.single false 1 : Bool → ℕ) true : ℝ) * a + (Pi.single false 1 : Bool → ℕ) false * b ≤ 1
    simp; linarith
  · change ((Pi.single true 1 : Bool → ℕ) true : ℝ) * a + (Pi.single true 1 : Bool → ℕ) false * b ≤ 1
    simp; linarith

/-- If the packings of two weights form a polymatroid, the inequality in Theorem 10 holds. -/
theorem bins_inequality {a b : ℝ} (hb0 : 0 < b) (hab : b < a) {p' q' k' : ℕ} (hD : bins a b = box p' q' k')
    {p k : ℕ} (hp : p * a ≤ 1) (hk : k * b ≤ 1) (hk' : 1 < (k + 1) * b) :
    p ≤ k ∧ p * a + (k - p) * b ≤ 1 := by
  let pt : ℕ → ℕ → Bool → ℕ := fun x y t => if t then x else y
  have key : ∀ x y : ℕ, (x : ℝ) * a + y * b ≤ 1 ↔ x ≤ p' ∧ y ≤ q' ∧ x + y ≤ k' := by
    intro x y
    have : pt x y ∈ bins a b ↔ pt x y ∈ box p' q' k' := by rw [hD]
    simpa [bins, box, pt] using this
  have h1 := (key p 0).1 (by simpa using hp)
  have h2 := (key 0 k).1 (by simpa using hk)
  have h3 : p ≤ k := by
    have : (p : ℝ) * b < (k + 1) * b := by
      have := mul_le_mul_of_nonneg_left hab.le (Nat.cast_nonneg (α := ℝ) p); linarith
    have : (p : ℝ) < k + 1 := lt_of_mul_lt_mul_right this hb0.le
    have : p < k + 1 := by exact_mod_cast this
    omega
  have h4 := (key p (k - p)).2 ⟨h1.1, by omega, by omega⟩
  rw [Nat.cast_sub h3] at h4
  exact ⟨h3, h4⟩

/-- Condition 3 holds if the packings of any two weights form a polymatroid. -/
theorem weightCondition_of_box {W : Set ℝ} (hW : ∀ w ∈ W, 0 < w ∧ w ≤ 1)
    (h : ∀ a ∈ W, ∀ b ∈ W, b < a → ∃ p q k, bins a b = box p q k) : WeightCondition W := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, le_rfl, .inl fun w hw => absurd hw (Set.notMem_empty _)⟩
  have hfl : ∀ w : W, ∃ k : ℕ, 1 ≤ k ∧ k * (w : ℝ) ≤ 1 ∧ 1 < (k + 1) * (w : ℝ) := fun w =>
    exists_floor (hW w w.2).1 (hW w w.2).2
  choose κ hκ1 hκ2 hκ3 using hfl
  -- `κ` is antitone
  have hanti : ∀ a b : W, κ a < κ b → (b : ℝ) < a := by
    intro a b hab
    by_contra hc; push Not at hc
    have h1 : (κ a + 1 : ℝ) ≤ κ b := by exact_mod_cast hab
    have h2 := (hW a a.2).1
    have h3 : (κ a + 1 : ℝ) * a ≤ κ b * b := mul_le_mul h1 hc h2.le (Nat.cast_nonneg _)
    linarith [hκ3 a, hκ2 b]
  have hpair : ∀ a b : W, (b : ℝ) < a → κ a ≤ κ b ∧ κ a * (a : ℝ) + (κ b - κ a) * b ≤ 1 := fun a b hab =>
    have ⟨_, _, _, hD⟩ := h a a.2 b b.2 hab
    bins_inequality (hW b b.2).1 hab hD (hκ2 a) (hκ2 b) (hκ3 b)
  -- the values of `κ` differ by at most one
  have hone : ∀ a b : W, κ b ≤ κ a + 1 := by
    intro a b
    by_contra hc; push Not at hc
    have hab := hanti a b (by omega)
    obtain ⟨_, h2⟩ := hpair a b hab
    have hb0 := (hW b b.2).1
    have h3 : (κ a + 2 : ℝ) ≤ κ b := by exact_mod_cast hc
    have h4 := hκ3 a
    have h5 := hκ3 b
    have h6 : (1 : ℝ) ≤ κ a := by exact_mod_cast hκ1 a
    have h7 : 2 * (b : ℝ) ≤ (κ b - κ a) * b := mul_le_mul_of_nonneg_right (by linarith) hb0.le
    have h8 : (a : ℝ) - b ≤ κ a * (a - b) := by nlinarith
    nlinarith
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : W, ∀ w : W, κ w ≤ κ b₀ := by
    have hne : (Set.range κ).Nonempty := ⟨_, ⟨w₀, hw₀⟩, rfl⟩
    have hbdd : BddAbove (Set.range κ) := ⟨κ ⟨w₀, hw₀⟩ + 1, by rintro _ ⟨w, rfl⟩; exact hone _ _⟩
    obtain ⟨b₀, hb₀⟩ := Nat.sSup_mem hne hbdd
    exact ⟨b₀, fun w => by rw [hb₀]; exact le_csSup hbdd ⟨w, rfl⟩⟩
  let k := κ b₀
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hκ1 b₀
  have hlow : ∀ w : W, 1 / (k + 1 : ℝ) < w := by
    intro w
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (κ w + 1 : ℝ) ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ (hb₀ w)
    have := mul_le_mul_of_nonneg_right h1 (hW w w.2).1.le
    linarith [hκ3 w]
  refine ⟨k, hκ1 b₀, ?_⟩
  by_cases hall : ∀ w : W, κ w = k
  · refine .inl fun w hw => ⟨hlow ⟨w, hw⟩, ?_⟩
    rw [le_div_iff₀ hk0]
    have := hκ2 ⟨w, hw⟩; rw [hall] at this; linarith
  · push Not at hall
    obtain ⟨w₁, hw₁⟩ := hall
    have h1 : κ w₁ < k := lt_of_le_of_ne (hb₀ w₁) hw₁
    have h2 : 2 ≤ k := by have := hκ1 w₁; omega
    have hk1 : (0 : ℝ) < k - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast h2
      linarith
    refine .inr ⟨h2, fun w hw => ⟨hlow ⟨w, hw⟩, ?_⟩, fun a ha b hb hak hbk => ?_⟩
    · rw [le_div_iff₀ hk1]
      have h3 : (k - 1 : ℝ) ≤ κ ⟨w, hw⟩ := by
        have : k ≤ κ ⟨w, hw⟩ + 1 := hone _ _
        have : (k : ℝ) ≤ κ ⟨w, hw⟩ + 1 := by exact_mod_cast this
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (hW w hw).1.le
      have h5 := hκ2 ⟨w, hw⟩
      simp only at h5; linarith
    · rw [div_lt_iff₀ hk0] at hak
      rw [le_div_iff₀ hk0] at hbk
      have h3 : κ ⟨a, ha⟩ = k - 1 := by
        have h4 := hone ⟨a, ha⟩ b₀
        have h5 : κ ⟨a, ha⟩ ≠ k := fun h => by
          have := hκ2 ⟨a, ha⟩; rw [h] at this; simp only at this; linarith
        have h6 := hb₀ ⟨a, ha⟩
        omega
      have h4 : κ ⟨b, hb⟩ = k := by
        refine le_antisymm (hb₀ _) ?_
        have h5 := hκ3 ⟨b, hb⟩
        simp only at h5
        have h6 : (k : ℝ) < κ ⟨b, hb⟩ + 1 := by
          refine lt_of_mul_lt_mul_right ?_ (hW b hb).1.le; linarith
        have h7 : k < κ ⟨b, hb⟩ + 1 := by exact_mod_cast h6
        omega
      have h5 : b < a := by
        have : (b : ℝ) * k < a * k := by linarith
        exact lt_of_mul_lt_mul_right this hk0.le
      obtain ⟨_, h6⟩ := hpair ⟨a, ha⟩ ⟨b, hb⟩ h5
      rw [h3, h4, Nat.cast_sub (by omega)] at h6
      push_cast at h6 ⊢; linarith

/-- Theorem 10, (2) ⇒ (3). -/
theorem WeightKonig.condition {W : Set ℝ} (hW : ∀ w ∈ W, 0 < w ∧ w ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    (h : WeightKonig W n) : WeightCondition W :=
  weightCondition_of_box hW fun a ha b hb hab =>
    box_of_konigN (h.bins ha hb) hn (bins_isLowerSet (hW a ha).1 (hW b hb).1)
      (bins_finite (hW b hb).1 hab (hW b hb).2) (bins_unit (hW a ha).2 (hW b hb).2)

/-- **Theorem 10.** For a set `W` of weights in `(0, 1]` the following are equivalent: the Kőnig property
for all numbers of colours; the Kőnig property for one number `n ≥ 2` of colours; condition 3. -/
theorem weight_theorem {W : Set ℝ} (hW : ∀ w ∈ W, 0 < w ∧ w ≤ 1) :
    [∀ n, WeightKonig W n, ∃ n, 2 ≤ n ∧ WeightKonig W n, WeightCondition W].TFAE := by
  tfae_have 1 → 2 := fun h => ⟨2, le_rfl, h 2⟩
  tfae_have 2 → 3 := fun ⟨_, hn, h⟩ => h.condition hW hn
  tfae_have 3 → 1 := fun h n => h.weightKonig n
  tfae_finish

end Trailcore
