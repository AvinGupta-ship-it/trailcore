import Trailcore.Gaps

/-!
# Consecutive points on edges

Theorem 15, statement about edges: consecutive points of `D` on an edge of its convex hull differ by a unit
vector or by a difference of two unit vectors.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T] [DecidableEq T]

/-- **Theorem 15 (edges).** Let `w` be a functional whose maximisers in `D` lie on a line, and let `p`, `q`
be two of them with no maximiser strictly between. Then `q - p` is `±e_t` or `e_s - e_t`. -/
theorem step_of_edge {D : Set (T → ℕ)} {n : ℕ} (hK : KonigN D n) (hn : 2 ≤ n) (hD : IsLowerSet D)
    (hfin : D.Finite) (hunit : ∀ t, Pi.single t 1 ∈ D) {w : T → ℝ} {p q : T → ℕ} (hp : p ∈ D) (hq : q ∈ D)
    (hmax : ∀ Q ∈ D, ev w Q ≤ ev w p) (heq : ev w q = ev w p) (hne : q ≠ p)
    (hface : ∀ Q ∈ D, ev w Q = ev w p → ∃ τ : ℝ, (τ ≤ 0 ∨ 1 ≤ τ) ∧ ∀ t, (Q t : ℝ) = p t + τ * (q t - p t)) :
    Step p q := by
  -- parameters of the maximisers
  let F : Set (T → ℕ) := {Q ∈ D | ev w Q = ev w p}
  have hF : F.Finite := hfin.subset fun _ h => h.1
  obtain ⟨u₀, hu₀⟩ : ∃ t, q t ≠ p t := by
    by_contra h; push Not at h; exact hne (funext h)
  have hδ : (q u₀ - p u₀ : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hu₀)
  let par : (T → ℕ) → ℝ := fun Q => ((Q u₀ : ℝ) - p u₀) / (q u₀ - p u₀)
  have hpar : ∀ Q ∈ F, (par Q ≤ 0 ∨ 1 ≤ par Q) ∧ ∀ t, (Q t : ℝ) = p t + par Q * (q t - p t) := by
    intro Q hQ
    obtain ⟨τ, h1, h2⟩ := hface Q hQ.1 hQ.2
    have h3 : par Q = τ := by simp only [par]; rw [h2 u₀]; field_simp; ring
    rw [h3]; exact ⟨h1, h2⟩
  have hpF : p ∈ F := ⟨hp, rfl⟩
  have hqF : q ∈ F := ⟨hq, heq⟩
  have parp : par p = 0 := by simp [par]
  have parq : par q = 1 := by simp only [par]; exact div_self hδ
  -- the end of the edge on the side of `p`, and the nearest point to it
  obtain ⟨P, hPF, hPmin⟩ := Set.exists_min_image F par hF ⟨p, hpF⟩
  obtain ⟨P₁, ⟨hP₁F, hP₁⟩, hP₁min⟩ := Set.exists_min_image {Q ∈ F | par P < par Q} par
    (hF.subset fun _ h => h.1) ⟨q, hqF, by rw [parq]; linarith [hPmin p hpF, parp ▸ hPmin p hpF]⟩
  let σ : ℝ := par P₁ - par P
  have hσ : 0 < σ := sub_pos.2 hP₁
  have hPmax : ∀ Q ∈ D, ev w Q ≤ ev w P := fun Q hQ => by rw [hPF.2]; exact hmax Q hQ
  have hPP : ∀ Q ∈ F, ∀ t, (Q t : ℝ) = P t + (par Q - par P) / σ * (P₁ t - P t) := by
    intro Q hQ t
    rw [(hpar Q hQ).2 t, (hpar P hPF).2 t, (hpar P₁ hP₁F).2 t]
    have : σ ≠ 0 := hσ.ne'
    field_simp
    simp only [σ]; ring
  have hne₁ : P₁ ≠ P := by rintro h; rw [h] at hP₁; exact lt_irrefl _ hP₁
  have hstep : Step P P₁ := by
    refine step_of_end (hK.rigidBound hD hfin hunit hn) hD hPF.1 hP₁F.1 hPmax (hP₁F.2.trans hPF.2.symm) hne₁ fun Q hQ hQw => ?_
    have hQF : Q ∈ F := ⟨hQ, hQw.trans hPF.2⟩
    refine ⟨(par Q - par P) / σ, ?_, hPP Q hQF⟩
    rcases eq_or_lt_of_le (hPmin Q hQF) with h | h
    · left; rw [h]; simp
    · right; rw [one_le_div₀ hσ]
      exact sub_le_sub_right (hP₁min Q ⟨hQF, h⟩) _
  -- no maximiser lies strictly between `p` and `q`
  have hbetween : ∀ Q ∈ F, ∀ t, p t ≠ q t → ¬ (min (p t) (q t) < Q t ∧ Q t < max (p t) (q t)) := by
    rintro Q hQ t htne ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := hpar Q hQ
    have h5 := h4 t
    rcases Nat.lt_or_ge (p t) (q t) with h | h
    · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
      have h1' : (p t : ℝ) < Q t := by exact_mod_cast h1
      have h2' : (Q t : ℝ) < q t := by exact_mod_cast h2
      have h6 : (0 : ℝ) < q t - p t := by linarith
      rcases h3 with h3 | h3 <;> nlinarith
    · have h : q t < p t := lt_of_le_of_ne h htne.symm
      rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
      have h1' : (q t : ℝ) < Q t := by exact_mod_cast h1
      have h2' : (Q t : ℝ) < p t := by exact_mod_cast h2
      have h6 : (q t - p t : ℝ) < 0 := by linarith
      rcases h3 with h3 | h3 <;> nlinarith
  -- steps `±e_t`: down-closed sets have no gaps in these directions
  have axis : ∀ {A B : T → ℕ} {t : T}, A ∈ F → B ∈ F → A ≠ B → (∀ u, u ≠ t → A u = B u) → A t ≤ B t →
      (∀ Q ∈ F, ¬ (A t < Q t ∧ Q t < B t)) → B = A + Pi.single t 1 := by
    intro A B t hA hB hAB hu hle hb
    have hlt : A t < B t := lt_of_le_of_ne hle fun h => hAB (funext fun u => by
      by_cases hut : u = t
      · rw [hut]; exact h
      · exact hu u hut)
    have h1 : A + Pi.single t 1 ≤ B := by
      intro u; by_cases hut : u = t
      · subst hut; simp only [Pi.add_apply, Pi.single_eq_same]; exact hlt
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hut]; exact (hu u hut).le
    have h2 : A + Pi.single t 1 ∈ F := by
      refine ⟨hD h1 hB.1, ?_⟩
      -- the functional vanishes on `e_t`
      have h3 : B = A + Pi.single t (B t - A t) := by
        funext u; by_cases hut : u = t
        · subst hut; simp only [Pi.add_apply, Pi.single_eq_same]; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hut, add_zero]; exact (hu u hut).symm
      have h4 : ev w B = ev w A + w t * ((B t - A t : ℕ) : ℝ) := by
        conv_lhs => rw [h3]
        rw [ev_add, ev_single]
      rw [hB.2, hA.2] at h4
      have h5 : ((B t - A t : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : B t - A t ≠ 0)
      have h6 : w t = 0 := (mul_eq_zero.1 (by linarith : w t * ((B t - A t : ℕ) : ℝ) = 0)).resolve_right h5
      rw [ev_add, ev_single, h6, hA.2]; simp
    have h3 := hb _ h2
    funext u; by_cases hut : u = t
    · subst hut
      have : (A + Pi.single u 1 : T → ℕ) u = A u + 1 := by simp
      rw [this] at h3 ⊢; omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hut, add_zero]; exact (hu u hut).symm
  have same : ∀ {t : T}, (∀ u, u ≠ t → P₁ u = P u) → ∀ u, u ≠ t → p u = q u := by
    intro t h u hu
    have h1 := hPP p hpF u
    have h2 := hPP q hqF u
    rw [h u hu, sub_self, mul_zero, add_zero] at h1 h2
    have : (p u : ℝ) = q u := by rw [h1, h2]
    exact_mod_cast this
  have axis' : ∀ {t : T}, (∀ u, u ≠ t → P₁ u = P u) → Step p q := by
    intro t h
    have h1 := same h
    have h2 : p t ≠ q t := fun h' => hne (funext fun u => by
      by_cases hut : u = t
      · rw [hut]; exact h'.symm
      · exact (h1 u hut).symm)
    rcases le_total (p t) (q t) with hle | hle
    · refine .inl ⟨t, axis hpF hqF hne.symm h1 hle fun Q hQ => ?_⟩
      have := hbetween Q hQ t h2; rwa [min_eq_left hle, max_eq_right hle] at this
    · refine .inr (.inl ⟨t, axis hqF hpF hne (fun u hu => (h1 u hu).symm) hle fun Q hQ => ?_⟩)
      have := hbetween Q hQ t h2; rwa [min_eq_right hle, max_eq_left hle] at this
  rcases hstep with ⟨t, h⟩ | ⟨t, h⟩ | ⟨s, t, hst, h⟩
  · exact axis' (t := t) fun u hu => by rw [h]; simp [Pi.single_eq_of_ne hu]
  · exact axis' (t := t) fun u hu => by rw [h]; simp [Pi.single_eq_of_ne hu]
  · -- direction `e_s - e_t`
    have c1 : P₁ s = P s + 1 := by have := congrFun h s; simpa [Pi.single_eq_of_ne hst] using this
    have c2 : P₁ t + 1 = P t := by have := congrFun h t; simpa [Pi.single_eq_of_ne hst.symm] using this
    have c3 : ∀ u, u ≠ s → u ≠ t → P₁ u = P u := fun u h1 h2 => by
      have := congrFun h u; simpa [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2] using this
    have c1' : (P₁ s : ℝ) - P s = 1 := by rw [c1]; push_cast; ring
    have c2' : (P₁ t : ℝ) - P t = -1 := by rw [← c2]; push_cast; ring
    have line : ∀ Q ∈ F, ∃ r : ℕ, (r : ℝ) = (par Q - par P) / σ ∧ Q + Pi.single t r = P + Pi.single s r := by
      intro Q hQ
      have h0 : 0 ≤ (par Q - par P) / σ := div_nonneg (sub_nonneg.2 (hPmin Q hQ)) hσ.le
      have h1 := hPP Q hQ s
      rw [c1', mul_one] at h1
      have h2 : P s ≤ Q s := by
        have : (P s : ℝ) ≤ Q s := by linarith
        exact_mod_cast this
      have hr : ((Q s - P s : ℕ) : ℝ) = (par Q - par P) / σ := by rw [Nat.cast_sub h2]; linarith
      refine ⟨Q s - P s, hr, funext fun u => ?_⟩
      by_cases hu : u = s
      · subst hu; simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst]; omega
      · by_cases hu' : u = t
        · subst hu'
          have h3 := hPP Q hQ u
          rw [c2', ← hr] at h3
          have h4 : ((Q u + (Q s - P s) : ℕ) : ℝ) = P u := by push_cast; linarith
          have h5 : Q u + (Q s - P s) = P u := by exact_mod_cast h4
          simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst.symm]; omega
        · have h3 := hPP Q hQ u
          rw [c3 u hu hu', sub_self, mul_zero, add_zero] at h3
          simp only [Pi.add_apply, Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu', add_zero]
          exact_mod_cast h3
    obtain ⟨a, ha, hpa⟩ := line p hpF
    obtain ⟨b, hb, hqb⟩ := line q hqF
    have hab : a < b := by
      have : (a : ℝ) < b := by
        rw [ha, hb]; exact div_lt_div_of_pos_right (by rw [parp, parq]; linarith) hσ
      exact_mod_cast this
    have ps : p s = P s + a := by have := congrFun hpa s; simpa [Pi.single_eq_of_ne hst] using this
    have qs : q s = P s + b := by have := congrFun hqb s; simpa [Pi.single_eq_of_ne hst] using this
    have hba : b = a + 1 := by
      by_contra hc
      obtain ⟨Q, hQ, hQw, hQl⟩ := no_gap hK hn hD hfin hunit hPF.1 hPmax hst
        (fun Q hQ hQw => (line Q ⟨hQ, hQw.trans hPF.2⟩).imp fun _ h => h.2) hq (heq.trans hPF.2.symm) hqb
        (a + 1) hab
      have Qs : Q s = P s + (a + 1) := by have := congrFun hQl s; simpa [Pi.single_eq_of_ne hst] using this
      refine hbetween Q ⟨hQ, hQw.trans hPF.2⟩ s (by omega) ⟨?_, ?_⟩
      · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
      · exact lt_of_lt_of_le (by omega) (le_max_right _ _)
    refine .inr (.inr ⟨s, t, hst, funext fun u => ?_⟩)
    have h1 := congrFun hpa u
    have h2 := congrFun hqb u
    subst hba
    by_cases hu : u = s
    · subst hu
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst] at h1 h2 ⊢; omega
    · by_cases hu' : u = t
      · subst hu'
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst.symm] at h1 h2 ⊢; omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hu'] at h1 h2 ⊢; omega

end Trailcore
