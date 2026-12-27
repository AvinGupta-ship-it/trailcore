import Trailcore.Konig
import Trailcore.Necessity
import Trailcore.TwoTypes

/-!
# Polymatroids and matroids

* `intPolymatroid_augment`: the exchange property of the integer points of a polymatroid.
* `exists_matroid_of_konigN`: Corollary 10.4(a), which is Theorem 2 for every number of colours.
* `linear_system`: Corollary 10.4(b), systems of linear inequalities.
* `exists_lift`, `konig_of_lift`: Proposition 10.7.
-/

namespace Trailcore

open Finset

variable {T : Type} [Fintype T] [DecidableEq T]

/-- The integer points of a polymatroid have the exchange property. -/
theorem intPolymatroid_augment {f : Finset T → ℕ} (hf : IsPolymatroidRank f) {x y : T → ℕ}
    (hx : x ∈ intPolymatroid f) (hy : y ∈ intPolymatroid f) (h : ∑ t, x t < ∑ t, y t) :
    ∃ t, x t < y t ∧ x + Pi.single t 1 ∈ intPolymatroid f := by
  by_contra hc
  push Not at hc
  -- tight sets
  have htight : ∀ t, x t < y t → ∃ A : Finset T, t ∈ A ∧ ∑ s ∈ A, x s = f A := by
    intro t ht
    have h1 := hc t ht
    simp only [intPolymatroid, Set.mem_ofPred_eq, not_forall, not_le] at h1
    obtain ⟨A, hA⟩ := h1
    have h2 := hx A
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single'] at hA
    by_cases htA : t ∈ A
    · simp only [htA, ite_true] at hA; exact ⟨A, htA, by omega⟩
    · simp only [htA, ite_false] at hA; omega
  have hunion : ∀ A B : Finset T, ∑ s ∈ A, x s = f A → ∑ s ∈ B, x s = f B → ∑ s ∈ A ∪ B, x s = f (A ∪ B) := by
    intro A B hA hB
    have h1 := sum_union_inter (s₁ := A) (s₂ := B) (f := x)
    have h2 := hf.submodular A B
    have h3 := hx (A ∪ B)
    have h4 := hx (A ∩ B)
    omega
  have hall : ∀ U : Finset T, (∀ t ∈ U, x t < y t) → ∃ A, U ⊆ A ∧ ∑ s ∈ A, x s = f A := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; exact ⟨∅, subset_rfl, by rw [hf.empty, sum_empty]⟩
    | insert t U _ ih =>
      intro hU
      obtain ⟨A, hA, hA'⟩ := ih fun s hs => hU s (mem_insert_of_mem hs)
      obtain ⟨B, hB, hB'⟩ := htight t (hU t (mem_insert_self _ _))
      exact ⟨B ∪ A, insert_subset (mem_union_left _ hB) (hA.trans subset_union_right), hunion _ _ hB' hA'⟩
  obtain ⟨A, hA, hA'⟩ := hall (univ.filter fun t => x t < y t) fun t ht => (mem_filter.1 ht).2
  have h1 := hy A
  have h2 : ∑ s ∈ Aᶜ, y s ≤ ∑ s ∈ Aᶜ, x s := sum_le_sum fun s hs => by
    by_contra hc'; push Not at hc'
    exact mem_compl.1 hs (hA (mem_filter.2 ⟨mem_univ _, hc'⟩))
  have h3 := sum_add_sum_compl A x
  have h4 := sum_add_sum_compl A y
  omega

/-- For a set system the values on sets determine membership, so its integer points need no convexity. -/
theorem setSys_eq_intPolymatroid {𝓘 : Set (Finset T)} (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) (hne : ∅ ∈ 𝓘) :
    setSys 𝓘 = intPolymatroid (rankOf (setSys 𝓘)) ∩ {x | ∀ t, x t ≤ 1} := by
  have hfin : (setSys 𝓘).Finite :=
    (Set.Finite.pi' fun _ : T => Set.finite_Iic 1).subset fun x hx t => hx.1 t
  have h0 : (0 : T → ℕ) ∈ setSys 𝓘 := ⟨fun _ => Nat.zero_le _, ∅, hne, fun t => by simp⟩
  apply Set.Subset.antisymm
  · intro x hx; exact ⟨fun A => le_rankOf hfin hx A, hx.1⟩
  · rintro x ⟨hx, hx1⟩
    let A : Finset T := univ.filter fun t => x t ≠ 0
    obtain ⟨y, hy, hyA⟩ := exists_rankOf hfin ⟨0, h0⟩ A
    refine setSys_isLowerSet hdown (fun t => ?_) hy
    by_contra hc
    have hc : y t < x t := not_le.1 hc
    have htA : t ∈ A := mem_filter.2 ⟨mem_univ _, by omega⟩
    have h1 := hx A
    rw [← hyA] at h1
    refine absurd h1 (not_le.2 (sum_lt_sum (fun s hs => ?_) ⟨t, htA, hc⟩))
    have h2 := hy.1 s
    have h3 := (mem_filter.1 hs).2
    omega

/-- **Corollary 10.4(a).** If a set system has property `K_n` for some `n ≥ 2`, it is the family of
independent sets of a matroid. -/
theorem exists_matroid_of_konigN (𝓘 : Set (Finset T)) (hsing : ∀ t, {t} ∈ 𝓘) (hne : ∅ ∈ 𝓘)
    (hdown : ∀ F ∈ 𝓘, ∀ G ⊆ F, G ∈ 𝓘) {n : ℕ} (hn : 2 ≤ n) (h : KonigN (setSys 𝓘) n) :
    ∃ M : Matroid T, ∀ F : Finset T, M.Indep (F : Set T) ↔ F ∈ 𝓘 := by
  have hfin : (setSys 𝓘).Finite :=
    (Set.Finite.pi' fun _ : T => Set.finite_Iic 1).subset fun x hx t => hx.1 t
  have hunit : ∀ t, Pi.single t 1 ∈ setSys 𝓘 := fun t =>
    ⟨fun s => by by_cases hs : s = t <;> simp [hs], {t}, hsing t, fun s => by
      by_cases hs : s = t <;> simp [hs]⟩
  have hlow := setSys_isLowerSet hdown
  have hf := isPolymatroidRank_rankOf (h.rigidBound hlow hfin hunit hn) hlow hfin
    ⟨0, fun _ => Nat.zero_le _, ∅, hne, fun t => by simp⟩
  let χ : Finset T → T → ℕ := fun F t => if t ∈ F then 1 else 0
  have hχ : ∀ F, F ∈ 𝓘 ↔ χ F ∈ setSys 𝓘 := by
    intro F
    constructor
    · intro hF; exact ⟨fun t => by simp only [χ]; split_ifs <;> omega, F, hF, fun t => by simp [χ]⟩
    · rintro ⟨_, G, hG, h2⟩
      have : F = G := by ext t; rw [← h2]; simp [χ]
      rw [this]; exact hG
  have hχs : ∀ F, ∑ t, χ F t = #F := by intro F; simp [χ]
  suffices haug : ∀ I J : Finset T, I ∈ 𝓘 → J ∈ 𝓘 → #I < #J → ∃ e ∈ J, e ∉ I ∧ insert e I ∈ 𝓘 from
    ⟨(IndepMatroid.ofFinset Set.univ (· ∈ 𝓘) hne (fun I J hJ hIJ => hdown J hJ I hIJ) haug
      (fun _ _ => Set.subset_univ _)).matroid, fun F => by simp⟩
  intro I J hI hJ hlt
  have hI' := (hχ I).1 hI
  have hJ' := (hχ J).1 hJ
  obtain ⟨t, h1, h2⟩ := intPolymatroid_augment hf (fun A => le_rankOf hfin hI' A)
    (fun A => le_rankOf hfin hJ' A) (by rw [hχs, hχs]; exact hlt)
  have htI : t ∉ I := fun ht => by simp only [χ, ht, ite_true] at h1; split_ifs at h1 <;> omega
  have htJ : t ∈ J := by by_contra ht; simp only [χ, ht, ite_false] at h1; omega
  refine ⟨t, htJ, htI, (hχ _).2 ?_⟩
  have h3 : χ (insert t I) = χ I + Pi.single t 1 := by
    funext s
    by_cases hs : s = t
    · subst hs; simp [χ, htI]
    · simp [χ, hs]
  rw [h3, setSys_eq_intPolymatroid hdown hne]
  refine ⟨h2, fun s => ?_⟩
  rw [← h3]; simp only [χ]; split_ifs <;> omega

/-- **Corollary 10.4(b).** If the integer points of a system of linear inequalities have property `K_n` for
some `n ≥ 2`, they are the integer points of an integral polymatroid. -/
theorem linear_system {ι : Type} (A : ι → T → ℝ) (b : ι → ℝ) {D : Set (T → ℕ)}
    (hDdef : D = {x | ∀ i, ∑ t, A i t * x t ≤ b i}) (hD : IsLowerSet D) (hfin : D.Finite)
    (hne : D.Nonempty) (hunit : ∀ t, Pi.single t 1 ∈ D) {n : ℕ} (hn : 2 ≤ n) (h : KonigN D n) :
    ∃ f, IsPolymatroidRank f ∧ D = intPolymatroid f := by
  obtain ⟨f, h1, _, h2⟩ := h.polymatroid hn hD hfin hne hunit
  refine ⟨f, h1, h2 fun x hx => ?_⟩
  have h3 : convexHull ℝ (toR '' D) ⊆ {y | ∀ i, ∑ t, A i t * y t ≤ b i} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩; rw [hDdef] at hy; exact hy
    · intro y hy z hz p q hp hq hpq i
      have h4 : ∑ t, A i t * (p • y + q • z) t = p * ∑ t, A i t * y t + q * ∑ t, A i t * z t := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun t _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h4]
      calc _ ≤ p * b i + q * b i :=
            add_le_add (mul_le_mul_of_nonneg_left (hy i) hp) (mul_le_mul_of_nonneg_left (hz i) hq)
        _ = b i := by rw [← add_mul, hpq, one_mul]
  have h4 : x ∈ {x : T → ℕ | ∀ i, ∑ t, A i t * x t ≤ b i} := h3 hx
  rw [hDdef]; exact h4

/-! ### Proposition 10.7 -/

/-- The matroid on `T × Fin N` in which a set is independent if and only if its vector of numbers of
elements `(t, ·)` is in the polymatroid. -/
theorem exists_lift {f : Finset T → ℕ} (hf : IsPolymatroidRank f) (N : ℕ) :
    ∃ M : Matroid (T × Fin N), ∀ F : Finset (T × Fin N), M.Indep (F : Set (T × Fin N)) ↔
      cnt Prod.fst F ∈ intPolymatroid f := by
  classical
  have hsum : ∀ F : Finset (T × Fin N), ∑ t, cnt Prod.fst F t = #F := by
    intro F
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    exact sum_congr rfl fun t _ => by unfold cnt; congr!
  have hmono : ∀ {x y : T → ℕ}, y ≤ x → x ∈ intPolymatroid f → y ∈ intPolymatroid f := fun h hx A =>
    (sum_le_sum fun t _ => h t).trans (hx A)
  have h0 : cnt Prod.fst (∅ : Finset (T × Fin N)) ∈ intPolymatroid f := by
    have : cnt Prod.fst (∅ : Finset (T × Fin N)) = 0 := by funext t; simp [cnt]
    intro A; rw [this]; simp
  suffices haug : ∀ I J : Finset (T × Fin N), cnt Prod.fst I ∈ intPolymatroid f →
      cnt Prod.fst J ∈ intPolymatroid f → #I < #J →
      ∃ e ∈ J, e ∉ I ∧ cnt Prod.fst (insert e I) ∈ intPolymatroid f from
    ⟨(IndepMatroid.ofFinset Set.univ (fun F => cnt Prod.fst F ∈ intPolymatroid f) h0
      (fun I J hJ hIJ => hmono (cnt_mono _ hIJ) hJ) haug (fun _ _ => Set.subset_univ _)).matroid,
      fun F => by simp⟩
  · intro I J hI hJ hlt
    obtain ⟨t, h1, h2⟩ := intPolymatroid_augment hf hI hJ (by rw [hsum, hsum]; exact hlt)
    rw [cnt_apply, cnt_apply] at h1
    obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_card_lt_card h1
    obtain ⟨heJ, het⟩ := mem_filter.1 he
    have heI : e ∉ I := fun h => he' (mem_filter.2 ⟨h, het⟩)
    refine ⟨e, heJ, heI, ?_⟩
    have h3 : cnt Prod.fst (insert e I) = cnt Prod.fst I + Pi.single t 1 := by
      funext s
      rw [Pi.add_apply, cnt_apply, cnt_apply, filter_insert]
      by_cases hs : s = t
      · subst hs
        simp only [het, ite_true, Pi.single_eq_same]
        rw [card_insert_of_notMem fun h => heI (mem_filter.1 h).1]
      · have : ¬ e.1 = s := fun h => hs (h.symm.trans het)
        simp only [this, ite_false, Pi.single_eq_of_ne hs, add_zero]
    rw [h3]; exact h2

/-- **Proposition 10.7.** Let `M` be a matroid on `T × Fin N` whose independent sets are the sets with
vector in `D`, where every sum of two members of `D` has entries at most `N`. If the valid splits of
every block minor of `M` contain a rerouting system, then `D` has the Kőnig property. -/
theorem konig_of_lift {D : Set (T → ℕ)} (hD : IsLowerSet D) {N : ℕ} {M : Matroid (T × Fin N)}
    (hM : ∀ F : Finset (T × Fin N), M.Indep (F : Set (T × Fin N)) ↔ cnt Prod.fst F ∈ D)
    (hN : ∀ x ∈ D, ∀ y ∈ D, ∀ t, x t + y t ≤ N) (hR : Reroutable M) (n : ℕ) : KonigN D n := by
  classical
  refine konigN_of_two hD (fun G hG => ?_) n
  -- different labels for the edges of one type at a vertex
  have label : ∀ {V : Type} (f : G.E → V) (l : G.E → Fin 2), Allowed D f G.type l →
      ∃ τ : G.E → T × Fin N, (∀ e, (τ e).1 = G.type e) ∧ ∀ e e', f e = f e' → τ e = τ e' → e = e' := by
    intro V f l hl
    have := Fintype.ofFinite G.E
    let B : V → T → Finset G.E := fun v t => univ.filter fun e => f e = v ∧ G.type e = t
    have hB : ∀ v t, #(B v t) ≤ N := by
      intro v t
      refine le_trans (le_of_eq ?_) (hN _ (hl v 0) _ (hl v 1) t)
      have h1 : B v t = ((cls f l v 0).filter fun e => G.type e = t) ∪
          (cls f l v 1).filter fun e => G.type e = t := by
        ext e
        simp only [B, mem_filter, mem_univ, true_and, mem_union, mem_cls]
        have : l e = 0 ∨ l e = 1 := by omega
        tauto
      rw [h1, card_union_of_disjoint]
      · rw [cnt_apply, cnt_apply]
      · rw [disjoint_left]; intro e h2 h3
        have h4 := (mem_cls.1 (mem_filter.1 h2).1).2
        have h5 := (mem_cls.1 (mem_filter.1 h3).1).2
        rw [h4] at h5; exact absurd h5 (by decide)
    have mB : ∀ e, e ∈ B (f e) (G.type e) := fun e => mem_filter.2 ⟨mem_univ _, rfl, rfl⟩
    refine ⟨fun e => (G.type e, Fin.castLE (hB _ _) ((B (f e) (G.type e)).equivFin ⟨e, mB e⟩)), fun _ => rfl,
      fun e e' h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    simp only at h3 h4
    have key : ∀ (v v' : V) (t t' : T) (_ : v = v') (_ : t = t') (h5 : e ∈ B v t) (h6 : e' ∈ B v' t'),
        ((B v t).equivFin ⟨e, h5⟩ : ℕ) = (B v' t').equivFin ⟨e', h6⟩ → e = e' := by
      rintro v _ t _ rfl rfl h5 h6 h7
      exact congrArg Subtype.val ((B v t).equivFin.injective (Fin.ext h7))
    exact key _ _ _ _ h1 h3 (mB e) (mB e') (congrArg Fin.val h4)
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  obtain ⟨τL, hL1, hL2⟩ := label G.left l hl
  obtain ⟨τR, hR1, hR2⟩ := label G.right r hr
  -- allowed classes are the classes with independent labels
  have key : ∀ {V : Type} (f : G.E → V) (τ : G.E → T × Fin N), (∀ e, (τ e).1 = G.type e) →
      (∀ e e', f e = f e' → τ e = τ e' → e = e') → ∀ c : G.E → Fin 2,
      Allowed (indepSys M) f τ c ↔ Allowed D f G.type c := by
    intro V f τ h1 h2 c
    refine forall_congr' fun v => forall_congr' fun i => ?_
    have hinj : Set.InjOn τ (cls f c v i) := fun e he e' he' h =>
      h2 e e' ((mem_cls.1 he).1.trans (mem_cls.1 he').1.symm) h
    rw [cnt_mem_indepSys, ← coe_image, hM]
    have h3 : cnt Prod.fst ((cls f c v i).image τ) = cnt G.type (cls f c v i) := by
      funext t
      rw [cnt_apply, cnt_apply, filter_image, card_image_of_injOn (hinj.mono fun e he => (mem_filter.1 he).1)]
      simp only [h1]
    rw [h3]; exact ⟨fun h => h.2, fun h => ⟨hinj, h⟩⟩
  obtain ⟨c, h1, h2⟩ := TwoSided.colour (indepSys_isLowerSet M) (indepSys_isLowerSet M) (hR.twoSided hR τL τR)
    G.left G.right ((key _ _ hL1 hL2 l).2 hl) ((key _ _ hR1 hR2 r).2 hr)
  exact ⟨c, (key _ _ hL1 hL2 c).1 h1, (key _ _ hR1 hR2 c).1 h2⟩

end Trailcore
