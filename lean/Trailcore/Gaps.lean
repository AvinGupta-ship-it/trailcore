import Trailcore.Edges

/-!
# Edges have no gaps

Theorem 15, second part: on an edge of the convex hull with direction `e_s - e_t` all integer points belong
to `D`. If a point is missing, either a transducer with a long step exists, or a path of stars leads to a
contradiction, because the class parameters along the path cannot jump over the missing point.
-/

namespace Trailcore

open Finset

variable {T : Type}

/-- Every number up to `n a` is a sum of `n` numbers at most `a`. -/
theorem exists_sum_le (a : ℕ) : ∀ (n j : ℕ), j ≤ n * a → ∃ r : Fin n → ℕ, (∀ i, r i ≤ a) ∧ ∑ i, r i = j
  | 0, j, h => ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at h ⊢; exact h.symm⟩
  | n + 1, j, h => by
    obtain ⟨r, hr, hs⟩ := exists_sum_le a n (j - min j a) (by
      rw [Nat.succ_mul] at h; rcases le_total j a with h1 | h1
      · rw [min_eq_left h1]; omega
      · rw [min_eq_right h1]; omega)
    refine ⟨Fin.cons (min j a) r, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using hr i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hs]
      have := min_le_left j a; omega

/-- **Theorem 15, no gaps.** Let the maximisers of `w` in `D` have the form `P + r (e_s - e_t)`. With
`P + m (e_s - e_t)` all points between `P` and it are in `D`. -/
theorem no_gap [Fintype T] [DecidableEq T] {D : Set (T → ℕ)} {n : ℕ} (hK : KonigN D n) (hn : 2 ≤ n)
    (hD : IsLowerSet D) (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) {w : T → ℝ} {P : T → ℕ}
    (hP : P ∈ D) (hmax : ∀ Q ∈ D, ev w Q ≤ ev w P) {s t : T} (hst : s ≠ t)
    (hface : ∀ Q ∈ D, ev w Q = ev w P → ∃ r : ℕ, Q + Pi.single t r = P + Pi.single s r)
    {Q : T → ℕ} {m : ℕ} (hQ : Q ∈ D) (hQw : ev w Q = ev w P) (hQm : Q + Pi.single t m = P + Pi.single s m) :
    ∀ r ≤ m, ∃ Q' ∈ D, ev w Q' = ev w P ∧ Q' + Pi.single t r = P + Pi.single s r := by
  classical
  let S : ℕ → Prop := fun r => ∃ Q' ∈ D, ev w Q' = ev w P ∧ Q' + Pi.single t r = P + Pi.single s r
  have S0 : S 0 := ⟨P, hP, rfl, by simp⟩
  -- coordinates of the points on the line
  have co : ∀ {Y : T → ℕ} {r : ℕ}, Y + Pi.single t r = P + Pi.single s r →
      Y s = P s + r ∧ Y t + r = P t ∧ ∀ u, u ≠ s → u ≠ t → Y u = P u := by
    intro Y r h
    refine ⟨?_, ?_, fun u h1 h2 => ?_⟩
    · have := congrFun h s; simpa [Pi.single_eq_of_ne hst] using this
    · have := congrFun h t; simpa [Pi.single_eq_of_ne hst.symm] using this
    · have := congrFun h u; simpa [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2] using this
  by_contra hc
  push Not at hc
  obtain ⟨r₁, hr₁, hr₁'⟩ := hc
  have hex : ∃ r, ¬ S r := ⟨r₁, fun ⟨Q', h1, h2, h3⟩ => hr₁' Q' h1 h2 h3⟩
  -- the first missing point `a + 1` and the next point `b` of `D`
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex; rw [h] at this; exact this S0
  have hle : ∀ r ≤ a, S r := fun r hr => by
    by_contra h; have := Nat.find_min' hex h; omega
  have hnot : ¬ S (a + 1) := ha ▸ Nat.find_spec hex
  have ham : a + 1 ≤ r₁ := ha ▸ Nat.find_min' hex fun ⟨Q', h1, h2, h3⟩ => hr₁' Q' h1 h2 h3
  have hSm : S m := ⟨Q, hQ, hQw, hQm⟩
  have hexb : ∃ b, a + 1 < b ∧ S b :=
    ⟨m, lt_of_le_of_ne (ham.trans hr₁) (fun h => hnot (h ▸ hSm)), hSm⟩
  obtain ⟨hab, hSb⟩ := Nat.find_spec hexb
  have hbmin : ∀ r, S r → r < Nat.find hexb → r ≤ a := by
    intro r hr hlt
    by_contra h
    rcases Nat.lt_or_ge (a + 1) r with h1 | h1
    · exact absurd (Nat.find_min' hexb ⟨h1, hr⟩) (not_le.2 hlt)
    · have : r = a + 1 := by omega
      exact hnot (this ▸ hr)
  generalize Nat.find hexb = b at hab hSb hbmin
  -- the functional does not change along the line
  have hws : w s = w t := by
    obtain ⟨B, _, hB, hB'⟩ := hSb
    have h1 : ev w (B + Pi.single t b) = ev w (P + Pi.single s b) := by rw [hB']
    rw [ev_add, ev_add, ev_single, ev_single, hB] at h1
    have h2 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    exact (mul_right_cancel₀ h2 (add_left_cancel h1)).symm
  rcases Nat.lt_or_ge (n * a) b with hbig | hsmall
  · -- a transducer with step `b`
    obtain ⟨B, hBD, hB, hB'⟩ := hSb
    obtain ⟨c1, c2, c3⟩ := co hB'
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hne : B ≠ P := fun h => by rw [h] at c1; omega
    have hR : IsRigid D n P B := by
      refine isRigid_of_line hP hBD hmax hB hne {τ | ∃ r : ℕ, S r ∧ τ = r / b} ?_ ?_ ?_
      · rintro τ ⟨r, _, rfl⟩; positivity
      · intro Y hY hYw
        obtain ⟨r, hr⟩ := hface Y hY hYw
        refine ⟨r / b, ⟨r, ⟨Y, hY, hYw, hr⟩, rfl⟩, fun u => ?_⟩
        obtain ⟨d1, d2, d3⟩ := co hr
        by_cases hu : u = s
        · subst hu; rw [d1, c1]; push_cast; field_simp; ring
        · by_cases hu' : u = t
          · subst hu'
            have e1 : (Y u : ℝ) = P u - r := by rw [← d2]; push_cast; ring
            have e2 : (B u : ℝ) = P u - b := by rw [← c2]; push_cast; ring
            rw [e1, e2]; field_simp; ring
          · rw [d3 u hu hu', c3 u hu hu']; ring
      · intro τ hτ hsum
        choose r hr hτr using hτ
        have h1 : ∑ i, r i = b := by
          have h2 : ∑ i, (r i : ℝ) / b = 1 := by rw [← hsum]; exact sum_congr rfl fun i _ => (hτr i).symm
          rw [← sum_div, div_eq_one_iff_eq hb0] at h2
          exact_mod_cast h2
        obtain ⟨j, hj⟩ : ∃ j, b ≤ r j := by
          by_contra hc'; push Not at hc'
          have h2 : ∑ i, r i ≤ ∑ _i : Fin n, a := sum_le_sum fun i _ => hbmin _ (hr i) (hc' i)
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
          omega
        refine ⟨j, fun i hi => ?_⟩
        have h2 := add_sum_erase univ r (mem_univ j)
        have h3 := single_le_sum (f := r) (fun k _ => Nat.zero_le _) (mem_erase.2 ⟨hi, mem_univ i⟩)
        have h4 : r i = 0 := by omega
        rw [hτr, h4]; simp
    have h1 := hR.sum_le hK hD hfin hunit hn
    have h2 : (B s - P s + (P s - B s)) + (B t - P t + (P t - B t)) ≤
        ∑ u, ((B u - P u) + (P u - B u)) := by
      rw [← sum_pair (f := fun u => (B u - P u) + (P u - B u)) hst]
      exact sum_le_sum_of_subset (subset_univ _)
    omega
  · -- a path of stars
    have hr_le : ∀ r, S r → r ≤ P t := by
      rintro r ⟨Y, _, _, hY⟩; have := (co hY).2.1; omega
    let X : ℕ → T → ℕ := fun j u => if u = s then n * P s + j else if u = t then n * P t - j else n * P u
    -- a decomposition from parameters
    have mk : ∀ j (r : Fin n → ℕ), (∀ i, S (r i)) → ∑ i, r i = j →
        ∃ x : Fin n → T → ℕ, (∀ i, x i ∈ D) ∧ ∀ u, ∑ i, x i u = X j u := by
      intro j r hr hs
      choose x hx hxw hxl using hr
      refine ⟨x, hx, fun u => ?_⟩
      by_cases hu : u = s
      · subst hu
        simp only [X, ite_true]
        rw [sum_congr rfl fun i _ => (co (hxl i)).1, sum_add_distrib, hs]; simp
      · by_cases hu' : u = t
        · subst hu'
          have h1 : ∑ i, (x i u + r i) = n * P u := by
            rw [sum_congr rfl fun i _ => (co (hxl i)).2.1]; simp
          rw [sum_add_distrib, hs] at h1
          simp only [X, hu, ite_true, ite_false]; omega
        · simp only [X, hu, hu', ite_false]
          rw [sum_congr rfl fun i _ => (co (hxl i)).2.2 u hu hu']; simp
    have hdec : ∀ j ≤ n * a + 1, ∃ r : Fin n → ℕ, (∀ i, S (r i)) ∧ ∑ i, r i = j := by
      intro j hj
      rcases Nat.lt_or_ge (n * a) j with h1 | h1
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        obtain ⟨r, hr, hs⟩ := exists_sum_le a k (j - b) (by rw [Nat.succ_mul] at hj; omega)
        refine ⟨Fin.cons b r, fun i => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i
          · simpa using hSb
          · simpa using hle _ (hr i)
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hs]; omega
      · obtain ⟨r, hr, hs⟩ := exists_sum_le a n j h1
        exact ⟨r, fun i => hle _ (hr i), hs⟩
    let ty : ℕ → T := fun j => if j % 2 = 0 then s else t
    have hty : ∀ j, ty j ≠ ty (j + 1) := by
      intro j
      by_cases h : j % 2 = 0
      · have h' : (j + 1) % 2 ≠ 0 := by omega
        simp only [ty, h, h', ite_true, ite_false]; exact hst
      · have h' : (j + 1) % 2 = 0 := by omega
        simp only [ty, h, h', ite_true, ite_false]; exact hst.symm
    obtain ⟨y, hy, hyj⟩ := hK.path hD (n * a + 1) X ty hty fun j hj => by
      obtain ⟨r, hr, hs⟩ := hdec j hj; exact mk j r hr hs
    -- all classes lie on the line
    have hXt : ∀ j ≤ n * a + 1, j ≤ n * P t := by
      intro j hj
      obtain ⟨r, hr, hs⟩ := hdec j hj
      rw [← hs]
      calc ∑ i, r i ≤ ∑ _i : Fin n, P t := sum_le_sum fun i _ => hr_le _ (hr i)
        _ = n * P t := by simp
    have hline : ∀ j ≤ n * a + 1, ∀ i, ∃ r, S r ∧ y j i s = P s + r ∧ y j i t + r = P t := by
      intro j hj i
      obtain ⟨h1, h2⟩ := hy j hj
      have h3 : ∑ i, ev w (y j i) = n * ev w P := by
        rw [sum_ev, ev, mul_sum]
        have h4 : ∀ u, w u * ((∑ i, y j i u : ℕ) : ℝ) = n * (w u * P u) +
            (if u = s then w s * j else 0) - (if u = t then w s * j else 0) := by
          intro u
          rw [h2 u]
          by_cases hu : u = s
          · subst hu; simp only [X, ite_true, hst, ite_false]; push_cast; ring
          · by_cases hu' : u = t
            · subst hu'
              simp only [X, ite_true, hu, ite_false]
              rw [Nat.cast_sub (hXt j hj), hws]; push_cast; ring
            · simp only [X, hu, hu', ite_false]; push_cast; ring
        rw [sum_congr rfl fun u _ => h4 u, sum_sub_distrib, sum_add_distrib]
        simp
      have h4 := ev_eq_of_sum hmax h1 h3 i
      obtain ⟨r, hr⟩ := hface _ (h1 i) h4
      exact ⟨r, ⟨_, h1 i, h4, hr⟩, (co hr).1, (co hr).2.1⟩
    choose! ρ hρS hρs hρt using hline
    have hρsum : ∀ j ≤ n * a + 1, ∑ i, ρ j i = j := by
      intro j hj
      have h1 := (hy j hj).2 s
      rw [sum_congr rfl fun i _ => hρs j hj i, sum_add_distrib] at h1
      simp only [X, ite_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
      omega
    -- the parameters do not decrease
    have hmono : ∀ j < n * a + 1, ∀ i, ρ j i ≤ ρ (j + 1) i := by
      intro j hj i
      obtain ⟨h1, h2⟩ := hyj j hj
      by_cases hp : j % 2 = 0
      · have h3 := h1 (by simp only [ty, hp, ite_true, X]; omega) i
        simp only [ty, hp, ite_true] at h3
        rw [hρs j hj.le i, hρs (j + 1) hj i] at h3; omega
      · have h3 := h2 (by simp only [ty, hp, ite_false, X, hst.symm, ite_true]; omega) i
        simp only [ty, hp, ite_false] at h3
        have h4 := hρt j hj.le i
        have h5 := hρt (j + 1) hj i
        omega
    -- so they never pass the missing point
    have hstay : ∀ j ≤ n * a + 1, ∀ i, ρ j i ≤ a := by
      intro j
      induction j with
      | zero =>
        intro h i
        have := hρsum 0 h
        rw [sum_eq_zero_iff] at this
        rw [this i (mem_univ _)]; exact Nat.zero_le _
      | succ j ih =>
        intro h i
        have h1 := ih (by omega)
        have h2 : ρ (j + 1) i ≤ ρ j i + 1 := by
          have h3 := hρsum j (by omega)
          have h4 := hρsum (j + 1) h
          have h5 := add_sum_erase univ (ρ j) (mem_univ i)
          have h6 := add_sum_erase univ (ρ (j + 1)) (mem_univ i)
          have h7 : ∑ k ∈ univ.erase i, ρ j k ≤ ∑ k ∈ univ.erase i, ρ (j + 1) k :=
            sum_le_sum fun k _ => hmono j (by omega) k
          omega
        have h3 := h1 i
        have h4 : ρ (j + 1) i ≠ a + 1 := fun h5 => hnot (h5 ▸ hρS (j + 1) h i)
        omega
    have h1 := hρsum (n * a + 1) le_rfl
    have h2 : ∑ i, ρ (n * a + 1) i ≤ ∑ _i : Fin n, a := sum_le_sum fun i _ => hstay _ le_rfl i
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega

end Trailcore
