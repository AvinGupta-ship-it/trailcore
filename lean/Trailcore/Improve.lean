import Trailcore.Edges
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Vertices, edges and improving steps

Elementary facts about finite sets of points, proved without the theory of polytopes: some maximiser of a
linear functional is the only maximiser of another one, and from a vertex that does not maximise a
functional an edge leads to a better point.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T]

/-- An integer vector as a real vector. -/
def toR (x : T → ℕ) : T → ℝ := fun t => x t

omit [Fintype T] in
theorem toR_injective : Function.Injective (toR : (T → ℕ) → T → ℝ) := fun x y h => by
  funext t; have := congrFun h t; exact Nat.cast_injective this

theorem ev_eq (w : T → ℝ) (x : T → ℕ) : ev w x = w ⬝ᵥ toR x := rfl

/-- Some maximiser of `u` on a finite set is the unique maximiser of another functional. -/
theorem exists_exposed {Z : Set (T → ℝ)} (hZ : Z.Finite) (hne : Z.Nonempty) (u : T → ℝ) :
    ∃ z ∈ Z, ∃ u' : T → ℝ, (∀ y ∈ Z, u ⬝ᵥ y ≤ u ⬝ᵥ z) ∧ ∀ y ∈ Z, y ≠ z → u' ⬝ᵥ y < u' ⬝ᵥ z := by
  obtain ⟨z₀, hz₀, hmax₀⟩ := Set.exists_max_image Z (fun y => u ⬝ᵥ y) hZ hne
  obtain ⟨z, ⟨hz, hzu⟩, hmax⟩ := Set.exists_max_image {y ∈ Z | u ⬝ᵥ y = u ⬝ᵥ z₀} (fun y => y ⬝ᵥ y)
    (hZ.subset fun y h => h.1) ⟨z₀, hz₀, rfl⟩
  have h1 : ∀ y ∈ Z, u ⬝ᵥ y ≤ u ⬝ᵥ z := fun y hy => by rw [hzu]; exact hmax₀ y hy
  -- a large multiple of `u` plus `z`
  have h2 : ∀ᶠ K : ℝ in Filter.atTop, ∀ y ∈ Z, u ⬝ᵥ y < u ⬝ᵥ z → z ⬝ᵥ y - z ⬝ᵥ z < K * (u ⬝ᵥ z - u ⬝ᵥ y) := by
    rw [Filter.eventually_all_finite hZ]
    intro y _
    by_cases h : u ⬝ᵥ y < u ⬝ᵥ z
    · filter_upwards [Filter.eventually_gt_atTop ((z ⬝ᵥ y - z ⬝ᵥ z) / (u ⬝ᵥ z - u ⬝ᵥ y))] with K hK _
      exact (div_lt_iff₀ (sub_pos.2 h)).1 hK
    · exact Filter.Eventually.of_forall fun K h' => absurd h' h
  obtain ⟨K, hK⟩ := h2.exists
  refine ⟨z, hz, K • u + z, h1, fun y hy hyz => ?_⟩
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rcases lt_or_eq_of_le (h1 y hy) with h | h
  · have := hK y hy h; linarith
  · have h3 : y ⬝ᵥ y ≤ z ⬝ᵥ z := hmax y ⟨hy, by rw [h, hzu]⟩
    have h4 : 0 < (z - y) ⬝ᵥ (z - y) := by
      obtain ⟨t, ht⟩ : ∃ t, y t ≠ z t := by
        by_contra hc; push Not at hc; exact hyz (funext hc)
      unfold dotProduct
      refine sum_pos' (fun i _ => mul_self_nonneg _) ⟨t, mem_univ _, ?_⟩
      exact mul_self_pos.2 (sub_ne_zero.2 (Ne.symm ht))
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y z] at h4
    rw [h]; linarith

/-- From a vertex `P` that does not maximise `u` some edge leads to a point with a larger value. The edge
is described by a functional `w`, and `P₁` is the nearest point on it. -/
theorem exists_improving_edge {D : Set (T → ℕ)} (hfin : D.Finite) {P : T → ℕ} (hP : P ∈ D) {v u : T → ℝ}
    (hv : ∀ Q ∈ D, Q ≠ P → ev v Q < ev v P) (hu : ∃ Q ∈ D, ev u P < ev u Q) :
    ∃ P₁ ∈ D, P₁ ≠ P ∧ ev u P < ev u P₁ ∧ ∃ w : T → ℝ, (∀ Q ∈ D, ev w Q ≤ ev w P) ∧ ev w P₁ = ev w P ∧
      ∀ Q ∈ D, ev w Q = ev w P → ∃ τ : ℝ, (τ = 0 ∨ 1 ≤ τ) ∧ ∀ t, (Q t : ℝ) = P t + τ * (P₁ t - P t) := by
  -- normalised directions
  let g : (T → ℕ) → ℝ := fun Q => ev v P - ev v Q
  let e : (T → ℕ) → T → ℝ := fun Q => (g Q)⁻¹ • (toR Q - toR P)
  have hg : ∀ Q ∈ D, Q ≠ P → 0 < g Q := fun Q hQ h => sub_pos.2 (hv Q hQ h)
  have he : ∀ Q ∈ D, Q ≠ P → toR Q - toR P = g Q • e Q := by
    intro Q hQ h; simp only [e]; rw [smul_inv_smul₀ (hg Q hQ h).ne']
  obtain ⟨Q₀, hQ₀, hQ₀u⟩ := hu
  have hQ₀P : Q₀ ≠ P := by rintro rfl; exact lt_irrefl _ hQ₀u
  have hZ : (e '' (D \ {P})).Finite := (hfin.subset Set.sdiff_subset).image e
  obtain ⟨z, hz, u', hzu, hzu'⟩ := exists_exposed hZ ⟨e Q₀, Q₀, ⟨hQ₀, hQ₀P⟩, rfl⟩ u
  have diff : ∀ (a : T → ℝ) Q, Q ∈ D → Q ≠ P → ev a Q - ev a P = g Q * (a ⬝ᵥ e Q) := by
    intro a Q hQ h
    rw [ev_eq, ev_eq, ← dotProduct_sub, he Q hQ h, dotProduct_smul, smul_eq_mul]
  have hzpos : 0 < u ⬝ᵥ z := by
    have h1 := hzu (e Q₀) ⟨Q₀, ⟨hQ₀, hQ₀P⟩, rfl⟩
    have h2 := diff u Q₀ hQ₀ hQ₀P
    have h3 : 0 < g Q₀ * (u ⬝ᵥ e Q₀) := by rw [← h2]; exact sub_pos.2 hQ₀u
    exact lt_of_lt_of_le (pos_of_mul_pos_right h3 (hg _ hQ₀ hQ₀P).le) h1
  -- the nearest point in the direction `z`
  obtain ⟨Q₁, ⟨hQ₁, hQ₁P⟩, hQ₁z⟩ := hz
  obtain ⟨P₁, ⟨hP₁, hP₁P, hP₁z⟩, hmin⟩ := Set.exists_min_image {Q ∈ D | Q ≠ P ∧ e Q = z} g
    (hfin.subset fun y h => h.1) ⟨Q₁, hQ₁, hQ₁P, hQ₁z⟩
  have hg₁ := hg P₁ hP₁ hP₁P
  have hve : ∀ Q ∈ D, Q ≠ P → v ⬝ᵥ e Q = -1 := by
    intro Q hQ h
    have h1 := diff v Q hQ h
    have h2 : ev v Q - ev v P = - g Q := by simp only [g]; ring
    have h3 : g Q * (v ⬝ᵥ e Q + 1) = 0 := by rw [mul_add, ← h1, h2]; ring
    have := (mul_eq_zero.1 h3).resolve_left (hg Q hQ h).ne'; linarith
  let w : T → ℝ := u' + (u' ⬝ᵥ z) • v
  have hw : ∀ Q ∈ D, Q ≠ P → ev w Q - ev w P = g Q * (u' ⬝ᵥ e Q - u' ⬝ᵥ z) := by
    intro Q hQ h
    rw [diff w Q hQ h, add_dotProduct, smul_dotProduct, hve Q hQ h, smul_eq_mul]; ring
  refine ⟨P₁, hP₁, hP₁P, ?_, w, fun Q hQ => ?_, ?_, fun Q hQ hQw => ?_⟩
  · have h1 := diff u P₁ hP₁ hP₁P
    rw [hP₁z] at h1
    have := mul_pos hg₁ hzpos; linarith
  · by_cases h : Q = P
    · rw [h]
    · have h1 := hw Q hQ h
      have h2 : u' ⬝ᵥ e Q ≤ u' ⬝ᵥ z := by
        by_cases h3 : e Q = z
        · rw [h3]
        · exact (hzu' _ ⟨Q, ⟨hQ, h⟩, rfl⟩ h3).le
      have := mul_nonneg (hg Q hQ h).le (sub_nonneg.2 h2); linarith
  · have h1 := hw P₁ hP₁ hP₁P
    rw [hP₁z, sub_self, mul_zero] at h1; linarith
  · by_cases h : Q = P
    · exact ⟨0, .inl rfl, fun t => by rw [h]; ring⟩
    · have h1 := hw Q hQ h
      rw [hQw, sub_self] at h1
      have h2 := (mul_eq_zero.1 h1.symm).resolve_left (hg Q hQ h).ne'
      have h3 : e Q = z := by
        by_contra h3
        have := hzu' _ ⟨Q, ⟨hQ, h⟩, rfl⟩ h3; linarith
      refine ⟨g Q / g P₁, .inr ((one_le_div₀ hg₁).2 (hmin Q ⟨hQ, h, h3⟩)), fun t => ?_⟩
      have h4 := congrFun (he Q hQ h) t
      have h5 := congrFun (he P₁ hP₁ hP₁P) t
      rw [h3] at h4; rw [hP₁z] at h5
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toR] at h4 h5
      rw [h5]; field_simp; linarith

end Trailcore
