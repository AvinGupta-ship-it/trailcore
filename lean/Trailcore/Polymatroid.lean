import Trailcore.Improve
import Trailcore.Consecutive
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The convex hull is an integral polymatroid

Second part of Theorem 15. If a finite down-closed set `D` of integer vectors contains the unit vectors
and has property `K_n` for some `n ≥ 2`, the convex hull of `D` is an integral polymatroid, and a convex
`D` is the set of its integer points.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T] [DecidableEq T]

/-- The indicator functional of a set of coordinates. -/
def ind (A : Finset T) : T → ℝ := fun t => if t ∈ A then 1 else 0

theorem ev_ind (A : Finset T) (x : T → ℕ) : ev (ind A) x = ((∑ t ∈ A, x t : ℕ) : ℝ) := by
  simp only [ev, ind, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]; push_cast; rfl

/-- For every nonnegative `w` some member of `D` attains the maximum of `x(A)` for all positive level sets
`A` of `w` at the same time. -/
theorem exists_greedy {D : Set (T → ℕ)} {n : ℕ} (hK : RigidBound D n) (hD : IsLowerSet D)
    (hfin : D.Finite) (hne : D.Nonempty) (w : T → ℝ) :
    ∃ x ∈ D, ∀ c : ℝ, 0 < c → ∀ y ∈ D, ∑ t with c ≤ w t, y t ≤ ∑ t with c ≤ w t, x t := by
  obtain ⟨z, ⟨x, hx, rfl⟩, v, hw, hv⟩ := exists_exposed (hfin.image toR) (hne.image toR) w
  have hw' : ∀ y ∈ D, ev w y ≤ ev w x := fun y hy => hw _ ⟨y, hy, rfl⟩
  refine ⟨x, hx, fun c hc => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hlt⟩ := hcon
  let A : Finset T := univ.filter fun t => c ≤ w t
  have hA : ∀ t, t ∈ A ↔ c ≤ w t := fun t => by simp [A]
  obtain ⟨P₁, hP₁, hne₁, hu, w', hmax, heq, hface⟩ := exists_improving_edge hfin hx (v := v) (u := ind A)
    (fun Q hQ h => hv _ ⟨Q, hQ, rfl⟩ fun h' => h (toR_injective h'))
    ⟨y, hy, by rw [ev_ind, ev_ind]; exact_mod_cast hlt⟩
  have hstep := step_of_end hK hD hx hP₁ hmax heq hne₁ hface
  have h1 := hw' P₁ hP₁
  rcases hstep with ⟨t, h⟩ | ⟨t, h⟩ | ⟨s, t, _, h⟩
  · rw [h, ev_add, ev_single] at hu h1
    have ht : t ∈ A := by by_contra ht; simp [ind, ht] at hu
    have := (hA t).1 ht
    push_cast at h1; linarith
  · rw [h, ev_add, ev_single] at hu
    have : (0 : ℝ) ≤ ind A t := by unfold ind; split_ifs <;> norm_num
    push_cast at hu; linarith
  · have h2 : ev (ind A) P₁ + ind A t = ev (ind A) x + ind A s := by
      have := congrArg (ev (ind A)) h; rw [ev_add, ev_add, ev_single, ev_single] at this
      simpa using this
    have h3 : ev w P₁ + w t = ev w x + w s := by
      have := congrArg (ev w) h; rw [ev_add, ev_add, ev_single, ev_single] at this
      simpa using this
    have hs : s ∈ A := by
      by_contra hs
      have e1 : ind A s = 0 := by simp [ind, hs]
      have : (0 : ℝ) ≤ ind A t := by unfold ind; split_ifs <;> norm_num
      linarith
    have ht : t ∉ A := by
      intro ht
      have e1 : ind A s = 1 := by simp [ind, hs]
      have e2 : ind A t = 1 := by simp [ind, ht]
      linarith
    have h4 := (hA s).1 hs
    have h5 := not_le.1 fun h => ht ((hA t).2 h)
    linarith

/-- The rank function of a finite set of integer vectors. -/
noncomputable def rankOf (D : Set (T → ℕ)) (A : Finset T) : ℕ := sSup ((fun x => ∑ t ∈ A, x t) '' D)

omit [Fintype T] [DecidableEq T] in
theorem le_rankOf {D : Set (T → ℕ)} (hfin : D.Finite) {x : T → ℕ} (hx : x ∈ D) (A : Finset T) :
    ∑ t ∈ A, x t ≤ rankOf D A := le_csSup (hfin.image _).bddAbove ⟨x, hx, rfl⟩

omit [Fintype T] [DecidableEq T] in
theorem exists_rankOf {D : Set (T → ℕ)} (hfin : D.Finite) (hne : D.Nonempty) (A : Finset T) :
    ∃ x ∈ D, ∑ t ∈ A, x t = rankOf D A := Nat.sSup_mem (hne.image _) (hfin.image _).bddAbove

/-- An integral polymatroid is given by a normalised, monotone, submodular integer function. -/
structure IsPolymatroidRank (f : Finset T → ℕ) : Prop where
  empty : f ∅ = 0
  mono : Monotone f
  submodular : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B

/-- The real points of the polymatroid with rank function `f`. -/
def polymatroid (f : Finset T → ℕ) : Set (T → ℝ) := {y | (∀ t, 0 ≤ y t) ∧ ∀ A, ∑ t ∈ A, y t ≤ f A}

/-- The integer points of the polymatroid with rank function `f`. -/
def intPolymatroid (f : Finset T → ℕ) : Set (T → ℕ) := {x | ∀ A, ∑ t ∈ A, x t ≤ f A}

omit [DecidableEq T] in
/-- Summation by layers: a vector with nonnegative sums over the positive level sets of `w ≥ 0` has a
nonnegative scalar product with `w`. -/
theorem layer_cake (z : T → ℝ) : ∀ (k : ℕ) (w : T → ℝ), (∀ t, 0 ≤ w t) → #{t | 0 < w t} = k →
    (∀ c : ℝ, 0 < c → 0 ≤ ∑ t with c ≤ w t, z t) → 0 ≤ ∑ t, w t * z t := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hw hk h
    let A : Finset T := univ.filter fun t => 0 < w t
    rcases A.eq_empty_or_nonempty with hA | hA
    · refine sum_nonneg fun t _ => ?_
      have : ¬ 0 < w t := fun h0 => by
        have : t ∈ A := mem_filter.2 ⟨mem_univ _, h0⟩
        rw [hA] at this; exact absurd this (notMem_empty _)
      rw [le_antisymm (not_lt.1 this) (hw t), zero_mul]
    · obtain ⟨s, hs, hmin⟩ := exists_min_image A w hA
      have hs0 : 0 < w s := (mem_filter.1 hs).2
      let w' : T → ℝ := fun t => if t ∈ A then w t - w s else 0
      have hAlt : ∀ t, t ∉ A → w t = 0 := fun t ht =>
        le_antisymm (not_lt.1 fun h0 => ht (mem_filter.2 ⟨mem_univ _, h0⟩)) (hw t)
      have hlev : ∀ c, 0 < c → (univ.filter fun t => c ≤ w' t) = univ.filter fun t => c + w s ≤ w t := by
        intro c hc
        ext t
        simp only [mem_filter, mem_univ, true_and, w']
        by_cases ht : t ∈ A
        · simp only [ht, ite_true]; constructor <;> intro h <;> linarith
        · simp only [ht, ite_false, hAlt t ht]; constructor <;> intro h <;> linarith
      have h1 := ih #{t | 0 < w' t} (by
        rw [← hk]
        refine card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
        · have h0 : 0 < w' t := (mem_filter.1 ht).2
          by_contra ht'
          have : w' t = 0 := by simp only [w']; exact ite_eq_right ht'
          rw [this] at h0; exact lt_irrefl _ h0
        · have h0 : 0 < w' s := (mem_filter.1 (hsub hs)).2
          simp only [w', hs, ite_true, sub_self] at h0; exact lt_irrefl _ h0) w' (fun t => by
          simp only [w']; split_ifs with ht
          · exact sub_nonneg.2 (hmin t ht)
          · exact le_rfl) rfl fun c hc => by rw [hlev c hc]; exact h _ (by linarith)
      have h2 := h (w s) hs0
      have h3 : (univ.filter fun t => w s ≤ w t) = A := by
        ext t
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h'; exact mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le hs0 h'⟩
        · intro h'; exact hmin t h'
      rw [h3] at h2
      have h4 : ∑ t, w t * z t = w s * ∑ t ∈ A, z t + ∑ t, w' t * z t := by
        have : ∑ t ∈ A, z t = ∑ t, if t ∈ A then z t else 0 := by rw [sum_ite_mem, univ_inter]
        rw [this, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        by_cases ht : t ∈ A
        · simp only [w', ht, ite_true]; ring
        · simp only [w', ht, ite_false, hAlt t ht]; ring
      rw [h4]
      have := mul_nonneg hs0.le h2
      linarith

section main
variable {D : Set (T → ℕ)} {n : ℕ}

/-- The rank function of `D` is the rank function of a polymatroid. -/
theorem isPolymatroidRank_rankOf (hK : RigidBound D n) (hD : IsLowerSet D) (hfin : D.Finite)
    (hne : D.Nonempty) : IsPolymatroidRank (rankOf D) where
  empty := by obtain ⟨x, _, h⟩ := exists_rankOf hfin hne ∅; rw [← h]; simp
  mono A B hAB := by
    obtain ⟨x, hx, h⟩ := exists_rankOf hfin hne A
    rw [← h]; exact (sum_le_sum_of_subset hAB).trans (le_rankOf hfin hx B)
  submodular A B := by
    -- a member of `D` that attains the rank of `A ∩ B` and of `A ∪ B`
    let w : T → ℝ := fun t => if t ∈ A ∩ B then 2 else if t ∈ A ∪ B then 1 else 0
    obtain ⟨x, hx, hmax⟩ := exists_greedy hK hD hfin hne w
    have h1 : (univ.filter fun t => (2 : ℝ) ≤ w t) = A ∩ B := by
      ext t; simp only [mem_filter, mem_univ, true_and, w]
      split_ifs with h1 h2
      · exact ⟨fun _ => h1, fun _ => le_rfl⟩
      · exact ⟨fun h => by norm_num at h, fun h => absurd h h1⟩
      · exact ⟨fun h => by norm_num at h, fun h => absurd h h1⟩
    have h2 : (univ.filter fun t => (1 : ℝ) ≤ w t) = A ∪ B := by
      ext t; simp only [mem_filter, mem_univ, true_and, w]
      split_ifs with h1 h2
      · exact ⟨fun _ => mem_union_left _ (mem_inter.1 h1).1, fun _ => by norm_num⟩
      · exact ⟨fun _ => h2, fun _ => le_rfl⟩
      · exact ⟨fun h => by norm_num at h, fun h => absurd h h2⟩
    obtain ⟨y, hy, hy'⟩ := exists_rankOf hfin hne (A ∩ B)
    obtain ⟨z, hz, hz'⟩ := exists_rankOf hfin hne (A ∪ B)
    have h3 := hmax 2 (by norm_num) y hy
    have h4 := hmax 1 (by norm_num) z hz
    rw [h1] at h3; rw [h2] at h4
    have h5 := sum_union_inter (s₁ := A) (s₂ := B) (f := x)
    have h6 := le_rankOf hfin hx A
    have h7 := le_rankOf hfin hx B
    omega

/-- **Theorem 15 (polymatroid).** The convex hull of `D` is the polymatroid of the rank function of
`D`. -/
theorem convexHull_eq_polymatroid (hK : RigidBound D n) (hD : IsLowerSet D) (hfin : D.Finite)
    (hne : D.Nonempty) :
    convexHull ℝ (toR '' D) = polymatroid (rankOf D) := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨fun t => Nat.cast_nonneg _, fun A => ?_⟩
      have := le_rankOf hfin hx A
      unfold toR; exact_mod_cast this
    · intro y hy z hz a b ha hb hab
      refine ⟨fun t => ?_, fun A => ?_⟩
      · exact add_nonneg (mul_nonneg ha (hy.1 t)) (mul_nonneg hb (hz.1 t))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        calc a * ∑ t ∈ A, y t + b * ∑ t ∈ A, z t ≤ a * rankOf D A + b * rankOf D A :=
              add_le_add (mul_le_mul_of_nonneg_left (hy.2 A) ha) (mul_le_mul_of_nonneg_left (hz.2 A) hb)
          _ = rankOf D A := by rw [← add_mul, hab, one_mul]
  · intro y hy
    by_contra hyD
    obtain ⟨f, u, hf, hfy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (toR '' D))
      ((hfin.image toR).isClosed_convexHull ℝ) hyD
    let c : T → ℝ := fun t => f (Pi.single t 1)
    have hfc : ∀ z : T → ℝ, f z = ∑ t, c t * z t := by
      intro z
      have h1 := (f : (T → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ z
      have h2 : ∀ t, (fun j => if t = j then (1 : ℝ) else 0) = (Pi.single t 1 : T → ℝ) := by
        intro t; funext j; simp [Pi.single_apply, eq_comm]
      simp only [h2, ContinuousLinearMap.coe_coe, smul_eq_mul] at h1
      rw [h1]; exact sum_congr rfl fun t _ => mul_comm _ _
    -- positive part of the functional
    let w : T → ℝ := fun t => max (c t) 0
    have hw : ∀ t, 0 ≤ w t := fun t => le_max_right _ _
    obtain ⟨x, hx, hmax⟩ := exists_greedy hK hD hfin hne w
    have h1 : ∑ t, w t * y t ≤ ∑ t, w t * x t := by
      have h2 := layer_cake (fun t => (x t : ℝ) - y t) _ w hw rfl fun a ha => by
        rw [sum_sub_distrib, sub_nonneg]
        refine (hy.2 _).trans ?_
        obtain ⟨z, hz, hz'⟩ := exists_rankOf hfin hne (univ.filter fun t => a ≤ w t)
        rw [← hz']; exact_mod_cast hmax a ha z hz
      simp only [mul_sub, sum_sub_distrib] at h2; linarith
    let x' : T → ℕ := fun t => if 0 ≤ c t then x t else 0
    have hx' : x' ∈ D := hD (fun t => by simp only [x']; split_ifs <;> omega) hx
    have h2 : f (toR x') = ∑ t, w t * x t := by
      rw [hfc]; refine sum_congr rfl fun t _ => ?_
      simp only [toR, x', w]
      split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.1 h).le]; simp
    have h3 : f y ≤ ∑ t, w t * y t := by
      rw [hfc]; exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hy.1 t)
    have h4 := hf _ (subset_convexHull ℝ _ ⟨x', hx', rfl⟩)
    linarith

/-- **Theorem 15 (convex systems).** If `D` contains all integer points of its convex hull, `D` is the set
of integer points of an integral polymatroid. -/
theorem eq_intPolymatroid (hK : RigidBound D n) (hD : IsLowerSet D) (hfin : D.Finite)
    (hne : D.Nonempty) (hconv : ∀ x, toR x ∈ convexHull ℝ (toR '' D) → x ∈ D) :
    IsPolymatroidRank (rankOf D) ∧ D = intPolymatroid (rankOf D) := by
  refine ⟨isPolymatroidRank_rankOf hK hD hfin hne, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx A; exact le_rankOf hfin hx A
  · intro x hx
    apply hconv
    rw [convexHull_eq_polymatroid hK hD hfin hne]
    exact ⟨fun t => Nat.cast_nonneg _, fun A => by unfold toR; exact_mod_cast hx A⟩

/-- **Theorem 15.** A finite down-closed set `D` that contains the unit vectors and has property `K_n` for
some `n ≥ 2` has an integral polymatroid as its convex hull. If `D` contains all integer points of its
convex hull, it is the set of integer points of this polymatroid. -/
theorem KonigN.polymatroid (hK : KonigN D n) (hn : 2 ≤ n) (hD : IsLowerSet D) (hfin : D.Finite)
    (hne : D.Nonempty) (hunit : ∀ t, Pi.single t 1 ∈ D) :
    ∃ f : Finset T → ℕ, IsPolymatroidRank f ∧ convexHull ℝ (toR '' D) = Trailcore.polymatroid f ∧
      ((∀ x, toR x ∈ convexHull ℝ (toR '' D) → x ∈ D) → D = intPolymatroid f) :=
  have h := hK.rigidBound hD hfin hunit hn
  ⟨rankOf D, isPolymatroidRank_rankOf h hD hfin hne, convexHull_eq_polymatroid h hD hfin hne,
    fun hc => (eq_intPolymatroid h hD hfin hne hc).2⟩

end main

end Trailcore
