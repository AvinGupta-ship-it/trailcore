import Trailcore.Hitting
import Trailcore.Minors
import Trailcore.Separated

/-!
# Strongly base reorderable matroids have infinitely many excluded minors

Theorem 8 and Corollary 9.1.
-/

namespace Trailcore

open scoped Matroid

section paving
variable {T : Type} [Finite T] [DecidableEq T]

/-- Families of `r`-sets with pairwise difference more than two define sparse paving matroids. -/
theorem exists_sparsePaving {r : ℕ} {H : Set (Finset T)}
    (hsep : ∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → 2 < (symmDiff X Y).card) (hne : ∃ B : Finset T, B.card = r ∧ B ∉ H) :
    ∃ M : Matroid T, IsSparsePaving M r H ∧ M.E = Set.univ := by
  let P : Set T → Prop := fun B => ∃ F : Finset T, (F : Set T) = B ∧ F.card = r ∧ F ∉ H
  have hex : Matroid.ExchangeProperty P := by
    rintro _ _ ⟨F, rfl, hF, hFH⟩ ⟨F', rfl, hF', hFH'⟩ a ha
    obtain ⟨ha1, ha2⟩ : a ∈ F ∧ a ∉ F' := by simpa using ha
    have hcard : (F' \ F).card = (F \ F').card := by
      have h1 := Finset.card_sdiff_add_card_inter F F'
      have h2 := Finset.card_sdiff_add_card_inter F' F
      rw [Finset.inter_comm] at h2; omega
    have hsw : ∀ y ∈ F' \ F, (insert y (F.erase a)).card = r := by
      intro y hy
      rw [Finset.card_insert_of_notMem (by simp [(Finset.mem_sdiff.1 hy).2]), Finset.card_erase_of_mem ha1]
      have := Finset.card_pos.2 ⟨a, ha1⟩; omega
    have hset : ∀ y, ((insert y (F.erase a) : Finset T) : Set T) = insert y ((F : Set T) \ {a}) := by
      intro y; simp
    by_cases h2 : ∃ y ∈ F' \ F, insert y (F.erase a) ∉ H
    · obtain ⟨y, hy, hyH⟩ := h2
      exact ⟨y, by simpa using hy, _, hset y, hsw y hy, hyH⟩
    · exfalso
      push Not at h2
      have hpos : 0 < (F' \ F).card := by
        rw [hcard]; exact Finset.card_pos.2 ⟨a, Finset.mem_sdiff.2 ⟨ha1, ha2⟩⟩
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
      have hyF := (Finset.mem_sdiff.1 hy).2
      by_cases h3 : ∃ z ∈ F' \ F, z ≠ y
      · obtain ⟨z, hz, hzy⟩ := h3
        have hzF := (Finset.mem_sdiff.1 hz).2
        have h4 : insert y (F.erase a) ≠ insert z (F.erase a) := by
          intro e
          have : z ∈ insert y (F.erase a) := e ▸ Finset.mem_insert_self _ _
          simp [hzy, hzF] at this
        have h5 := hsep _ (h2 y hy) _ (h2 z hz) h4
        have h6 : symmDiff (insert y (F.erase a)) (insert z (F.erase a)) ⊆ {y, z} := by
          intro x hx
          simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
        have h7 := Finset.card_le_card h6
        have h8 : ({y, z} : Finset T).card ≤ 2 := Finset.card_le_two
        omega
      · -- only one exchange is possible, and it leads to `F'`
        push Not at h3
        have h4 : insert y (F.erase a) = F' := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hsw y hy, hF'])
          have hone : (F \ F').card = 1 := by
            rw [← hcard, Finset.card_eq_one]
            exact ⟨y, Finset.eq_singleton_iff_unique_mem.2 ⟨hy, h3⟩⟩
          obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hone
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact (Finset.mem_sdiff.1 hy).1
          · obtain ⟨hxa, hxF⟩ := Finset.mem_erase.1 hx
            by_contra hxF'
            have e1 : x ∈ F \ F' := Finset.mem_sdiff.2 ⟨hxF, hxF'⟩
            have e2 : a ∈ F \ F' := Finset.mem_sdiff.2 ⟨ha1, ha2⟩
            rw [hb, Finset.mem_singleton] at e1 e2
            exact hxa (e1.trans e2.symm)
        exact hFH' (h4 ▸ h2 y hy)
  obtain ⟨B, hB⟩ := hne
  refine ⟨Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ P ⟨B, B, rfl, hB⟩ hex
    fun _ _ => Set.subset_univ _, fun F => ?_, rfl⟩
  rw [Matroid.ofIsBaseOfFinite_isBase]
  constructor
  · rintro ⟨F', h1, h2⟩
    obtain rfl : F' = F := Finset.coe_injective h1
    exact h2
  · intro h; exact ⟨F, rfl, h⟩

/-- Every minor of a separated sparse paving matroid whose rank is at most `d` is strongly base
reorderable. -/
theorem sbro_of_minor {M Q : Matroid T} {r d : ℕ} {H : Set (Finset T)} (hM : IsSparsePaving M r H)
    (hsep : ∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → 2 * d < (symmDiff X Y).card) (hQ : Q ≤m M)
    {A₀ : Set T} (hA₀ : Q.IsBase A₀) (hd : A₀.ncard ≤ d) : SBRO Q := by
  classical
  obtain ⟨K₀, hK₀, hbase⟩ := exists_basis_minor hQ
  let K : Finset T := (Set.toFinite K₀).toFinset
  have hKc : (K : Set T) = K₀ := Set.Finite.coe_toFinset _
  have hQb : ∀ X : Finset T, Q.IsBase (X : Set T) ↔ (X : Set T) ⊆ Q.E ∧ (X ∪ K).card = r ∧ X ∪ K ∉ H := by
    intro X
    rw [hbase, ← hKc, ← Finset.coe_union, hM]
  intro A B hA hB
  refine ⟨A, B, hA, hB, rfl, rfl, ?_⟩
  obtain ⟨hAE, hAc, hAH⟩ := (hQb A).1 hA
  obtain ⟨hBE, hBc, hBH⟩ := (hQb B).1 hB
  have hdK : ∀ x ∈ Q.E, x ∉ K := fun x hx hxK =>
    (Set.disjoint_left.1 hK₀) (by rw [← hKc]; exact Finset.mem_coe.2 hxK) hx
  have hcAB : A.card = B.card := by
    have := hA.ncard_eq_ncard_of_isBase hB
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  have hAd : A.card ≤ d := by
    have := hA.ncard_eq_ncard_of_isBase hA₀
    rw [Set.ncard_coe_finset] at this; omega
  have hUW : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2; omega
  obtain ⟨φ₀, hφ₀⟩ := exists_bijOn hUW
  have hAK : ∀ x ∈ A, x ∉ K := fun x hx => hdK x (hAE (Finset.mem_coe.2 hx))
  have hBK : ∀ x ∈ B, x ∉ K := fun x hx => hdK x (hBE (Finset.mem_coe.2 hx))
  -- exchanging along a bijection keeps the size
  have hsize : ∀ φ : T → T, Set.BijOn φ (A \ B : Finset T) (B \ A : Finset T) → ∀ X ⊆ A \ B,
      ((A \ X ∪ X.image φ : Finset T) : Set T) ⊆ Q.E ∧ ((A \ X ∪ X.image φ) ∪ K).card = r := by
    intro φ hφ X hX
    have him : X.image φ ⊆ B \ A := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_coe.1 (hφ.mapsTo (Finset.mem_coe.2 (hX hy)))
    have hXA : X ⊆ A := hX.trans Finset.sdiff_subset
    constructor
    · intro x hx
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
      · exact hAE (Finset.mem_coe.2 (Finset.mem_sdiff.1 h).1)
      · exact hBE (Finset.mem_coe.2 (Finset.mem_sdiff.1 (him h)).1)
    · have d1 : Disjoint (A \ X) (X.image φ) := by
        rw [Finset.disjoint_left]
        intro x h1 h2; exact (Finset.mem_sdiff.1 (him h2)).2 (Finset.mem_sdiff.1 h1).1
      have d2 : Disjoint (A \ X ∪ X.image φ) K := by
        rw [Finset.disjoint_left]
        intro x h1
        rcases Finset.mem_union.1 h1 with h | h
        · exact hAK x (Finset.mem_sdiff.1 h).1
        · exact hBK x (Finset.mem_sdiff.1 (him h)).1
      have d3 : Disjoint A K := Finset.disjoint_left.2 hAK
      rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
        Finset.card_sdiff_of_subset hXA, Finset.card_image_of_injOn (hφ.injOn.mono (Finset.coe_subset.2 hX))]
      rw [Finset.card_union_of_disjoint d3] at hAc
      have := Finset.card_le_card hXA
      omega
  -- at most one exchanged set is a circuit-hyperplane
  have huniq : ∀ Y₁ Y₂ : Finset T, Y₁ ⊆ A ∪ B → Y₂ ⊆ A ∪ B → A ∩ B ⊆ Y₁ → A ∩ B ⊆ Y₂ →
      Y₁ ∪ K ∈ H → Y₂ ∪ K ∈ H → Y₁ ∪ K = Y₂ ∪ K := by
    intro Y₁ Y₂ h1 h2 h3 h4 h5 h6
    by_contra hne
    have h7 := hsep _ h5 _ h6 hne
    have h8 : symmDiff (Y₁ ∪ K) (Y₂ ∪ K) ⊆ (A \ B) ∪ (B \ A) := by
      have aux : ∀ {Y Y' : Finset T}, Y ⊆ A ∪ B → A ∩ B ⊆ Y' → ∀ x, x ∈ Y ∪ K → x ∉ Y' ∪ K →
          x ∈ (A \ B) ∪ (B \ A) := by
        intro Y Y' hY hY' x hx hx'
        rw [Finset.mem_union, not_or] at hx'
        have hxY : x ∈ Y := (Finset.mem_union.1 hx).resolve_right hx'.2
        have hxn : ¬ (x ∈ A ∧ x ∈ B) := fun h => hx'.1 (hY' (Finset.mem_inter.2 h))
        rcases Finset.mem_union.1 (hY hxY) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, fun h' => hxn ⟨h, h'⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, fun h' => hxn ⟨h', h⟩⟩)
      intro x hx
      rcases Finset.mem_symmDiff.1 hx with h | h
      · exact aux h1 h4 x h.1 h.2
      · exact aux h2 h3 x h.1 h.2
    have h9 := (Finset.card_le_card h8).trans (Finset.card_union_le _ _)
    have h10 : (A \ B).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
    omega
  have hincl : ∀ φ : T → T, Set.BijOn φ (A \ B : Finset T) (B \ A : Finset T) → ∀ X ⊆ A \ B,
      A \ X ∪ X.image φ ⊆ A ∪ B ∧ A ∩ B ⊆ A \ X ∪ X.image φ := by
    intro φ hφ X hX
    constructor
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_union_right _ (Finset.mem_sdiff.1 (Finset.mem_coe.1
          (hφ.mapsTo (Finset.mem_coe.2 (hX hy))))).1
    · intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hx
      exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h1, fun h => (Finset.mem_sdiff.1 (hX h)).2 h2⟩)
  by_cases hbad : ∃ X ⊆ A \ B, (A \ X ∪ X.image φ₀) ∪ K ∈ H
  · obtain ⟨X₀, hX₀, hH₀⟩ := hbad
    set Y₀ := A \ X₀ ∪ X₀.image φ₀ with hY₀
    -- the bad set contains some `u ∈ A \ B` and some `w ∈ B \ A`
    obtain ⟨u, hu, huY⟩ : ∃ u ∈ A \ B, u ∈ Y₀ := by
      by_contra hcon
      push Not at hcon
      have : X₀ = A \ B := by
        refine hX₀.antisymm fun x hx => ?_
        by_contra h
        exact hcon x hx (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hx).1, h⟩))
      have e : Y₀ = B := by
        have h1 : X₀.image φ₀ = B \ A := by
          apply Finset.coe_injective; rw [Finset.coe_image, this]; exact hφ₀.image_eq
        rw [hY₀, h1, this]; ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      exact hBH (e ▸ hH₀)
    obtain ⟨w, hw, hwY⟩ : ∃ w ∈ B \ A, w ∈ Y₀ := by
      by_contra hcon
      push Not at hcon
      have : X₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        exact hcon (φ₀ x) (Finset.mem_coe.1 (hφ₀.mapsTo (Finset.mem_coe.2 (hX₀ hx))))
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      have e : Y₀ = A := by rw [hY₀, this]; simp
      exact hAH (e ▸ hH₀)
    -- pair them
    obtain ⟨v, hv, hvw⟩ := hφ₀.surjOn (Finset.mem_coe.2 hw)
    have hφ := bijOn_swap hφ₀ hu (Finset.mem_coe.1 hv)
    have hφu : (φ₀ ∘ Equiv.swap u v) u = w := by simp [hvw]
    refine ⟨φ₀ ∘ Equiv.swap u v, hφ, fun X hX => ?_⟩
    obtain ⟨h1, h2⟩ := hsize _ hφ X hX
    refine (hQb _).2 ⟨h1, h2, fun hH => ?_⟩
    obtain ⟨i1, i2⟩ := hincl _ hφ X hX
    obtain ⟨i3, i4⟩ := hincl _ hφ₀ X₀ hX₀
    have he := huniq _ _ i1 i3 i2 i4 hH hH₀
    have m1 : u ∈ (A \ X ∪ X.image (φ₀ ∘ Equiv.swap u v)) ∪ K := by
      rw [he]; exact Finset.mem_union_left _ huY
    have m2 : w ∈ (A \ X ∪ X.image (φ₀ ∘ Equiv.swap u v)) ∪ K := by
      rw [he]; exact Finset.mem_union_left _ hwY
    have hwK := hBK w (Finset.mem_sdiff.1 hw).1
    have huK := hAK u (Finset.mem_sdiff.1 hu).1
    have huX : u ∉ X := by
      intro huX
      simp only [Finset.mem_union, Finset.mem_sdiff, huX, not_true, and_false, false_or, huK, or_false] at m1
      obtain ⟨y, hy, e⟩ := Finset.mem_image.1 m1
      have := Finset.mem_coe.1 (hφ.mapsTo (Finset.mem_coe.2 (hX hy)))
      rw [e] at this
      exact (Finset.mem_sdiff.1 this).2 (Finset.mem_sdiff.1 hu).1
    simp only [Finset.mem_union, Finset.mem_sdiff, (Finset.mem_sdiff.1 hw).2, false_and, false_or, hwK,
      or_false] at m2
    obtain ⟨y, hy, e⟩ := Finset.mem_image.1 m2
    have := hφ.injOn (Finset.mem_coe.2 (hX hy)) (Finset.mem_coe.2 hu) (e.trans hφu.symm)
    exact huX (this ▸ hy)
  · push Not at hbad
    refine ⟨φ₀, hφ₀, fun X hX => ?_⟩
    obtain ⟨h1, h2⟩ := hsize _ hφ₀ X hX
    exact (hQb _).2 ⟨h1, h2, hbad X hX⟩

end paving

/-- A sparse paving matroid whose circuit-hyperplanes contain a transversal of every pairing is not
strongly base reorderable. -/
theorem not_sbro_of_hitting {r : ℕ} (hr : 2 ≤ r) {H : Set (Finset (Fin (2 * r)))}
    {M : Matroid (Fin (2 * r))} (hM : IsSparsePaving M r H)
    (hsep : ∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → 2 < (symmDiff X Y).card)
    (hhit : ∀ σ : Fin (2 * r) → Fin (2 * r), IsPairing σ → ∃ X ∈ H, IsTransversal σ X) : ¬ SBRO M := by
  classical
  -- there are two complementary bases
  obtain ⟨X, hXc, hX, hX'⟩ : ∃ X : Finset (Fin (2 * r)), X.card = r ∧ X ∉ H ∧ Xᶜ ∉ H := by
    obtain ⟨X, _, hXc⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (Fin (2 * r))).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have hcc : Xᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hXc]; omega
    by_cases h0 : X ∉ H ∧ Xᶜ ∉ H
    · exact ⟨X, hXc, h0⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 (show 1 < Xᶜ.card by omega)
    rw [Finset.mem_compl] at hy hz
    let W : Fin (2 * r) → Finset (Fin (2 * r)) := fun y => insert y (X.erase x)
    have hWc : ∀ y, y ∉ X → (W y).card = r := by
      intro y hy
      rw [Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_of_mem hx]; omega
    have hxy : ∀ {y}, y ∉ X → y ≠ x := fun hy e => hy (e ▸ hx)
    have d1 : ∀ y, y ∉ X → symmDiff X (W y) ⊆ {x, y} := by
      intro y hy u hu
      simp only [W, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hu ⊢
      tauto
    have d2 : symmDiff (W y) (W z) ⊆ {y, z} := by
      intro u hu
      simp only [W, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hu ⊢
      tauto
    have dc : ∀ A B : Finset (Fin (2 * r)), symmDiff Aᶜ Bᶜ = symmDiff A B := by
      intro A B; ext u; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
    have n1 : ∀ y, y ∉ X → X ≠ W y := by
      intro y hy e; exact hy (by rw [e]; exact Finset.mem_insert_self _ _)
    have n2 : W y ≠ W z := by
      intro e
      have : z ∈ W y := e ▸ Finset.mem_insert_self _ _
      simp only [W, Finset.mem_insert, Finset.mem_erase, hz, and_false, or_false] at this
      exact hyz this.symm
    have small : ∀ {A B : Finset (Fin (2 * r))} {u v}, A ≠ B → symmDiff A B ⊆ {u, v} → A ∈ H → B ∉ H := by
      intro A B u v hne hsub hA hB
      have h1 := hsep A hA B hB hne
      have h2 := Finset.card_le_card hsub
      have h3 : ({u, v} : Finset (Fin (2 * r))).card ≤ 2 := Finset.card_le_two
      omega
    have nc : ∀ {A B : Finset (Fin (2 * r))}, A ≠ B → Aᶜ ≠ Bᶜ := fun h e => h (compl_injective e)
    by_cases h1 : X ∈ H
    · by_cases h2 : (W y)ᶜ ∈ H
      · exact ⟨W z, hWc z hz, small (n1 z hz) (d1 z hz) h1, small (nc n2) (by rw [dc]; exact d2) h2⟩
      · exact ⟨W y, hWc y hy, small (n1 y hy) (d1 y hy) h1, h2⟩
    · have h1' : Xᶜ ∈ H := by tauto
      by_cases h2 : W y ∈ H
      · exact ⟨W z, hWc z hz, small n2 d2 h2, small (nc (n1 z hz)) (by rw [dc]; exact d1 z hz) h1'⟩
      · exact ⟨W y, hWc y hy, h2, small (nc (n1 y hy)) (by rw [dc]; exact d1 y hy) h1'⟩
  intro hS
  have hcc : Xᶜ.card = r := by rw [Finset.card_compl, Fintype.card_fin, hXc]; omega
  have hsd : symmDiff X Xᶜ = Finset.univ := by ext u; simp [Finset.mem_symmDiff, em]
  have hin : X ∩ Xᶜ = ∅ := Finset.inter_compl X
  obtain ⟨σ, h1, h2, h3, h4⟩ := sbro_iff_reducible.1 hS X Xᶜ ((hM X).2 ⟨hXc, hX⟩) ((hM Xᶜ).2 ⟨hcc, hX'⟩)
  rw [hsd] at h1 h2 h3 h4
  obtain ⟨Y, hY, hYσ⟩ := hhit σ ⟨fun p => h2 p (Finset.mem_univ _), fun p => h3 p (Finset.mem_univ _)⟩
  have := (h4 Y (Finset.subset_univ _) fun p _ => hYσ p).2.1
  rw [hin, Finset.empty_union] at this
  exact ((hM Y).1 this).2 hY

/-- For all large `r` there is a sparse paving matroid of rank `r` on `2r` elements whose
circuit-hyperplanes pairwise differ in more than `2d` elements and which is not strongly base
reorderable. -/
theorem exists_sparsePaving_not_sbro (d : ℕ) (hd : 1 ≤ d) : ∃ r₀, ∀ r ≥ r₀, 2 ≤ r ∧
    ∃ (H : Set (Finset (Fin (2 * r)))) (M : Matroid (Fin (2 * r))), IsSparsePaving M r H ∧
      (∀ X ∈ H, ∀ Y ∈ H, X ≠ Y → 2 * d < (symmDiff X Y).card) ∧ ¬ SBRO M := by
  obtain ⟨r₀, hr₀⟩ := exists_hitting d
  refine ⟨max r₀ 2, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := le_trans (le_max_right _ _) hr
  obtain ⟨H, _, hsep, hhit⟩ := hr₀ r (le_trans (le_max_left _ _) hr)
  have hsep2 : ∀ X ∈ (H : Set (Finset (Fin (2 * r)))), ∀ Y ∈ (H : Set (Finset (Fin (2 * r)))),
      X ≠ Y → 2 < (symmDiff X Y).card := fun X hX Y hY hne => by
    have := hsep X (Finset.mem_coe.1 hX) Y (Finset.mem_coe.1 hY) hne; omega
  -- some `r`-set is not in the family
  have hne : ∃ B : Finset (Fin (2 * r)), B.card = r ∧ B ∉ (H : Set (Finset (Fin (2 * r)))) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨X, _, hXc⟩ := Finset.exists_subset_card_eq
      (show r ≤ (Finset.univ : Finset (Fin (2 * r))).card by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < X.card by omega)
    obtain ⟨y, hy⟩ : ∃ y, y ∉ X := by
      by_contra h
      push Not at h
      have : X = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [this, Finset.card_univ, Fintype.card_fin] at hXc; omega
    have h1 : (insert y (X.erase x)).card = r := by
      rw [Finset.card_insert_of_notMem (by simp [hy]), Finset.card_erase_of_mem hx]; omega
    have h2 := hsep2 X (hcon X hXc) _ (hcon _ h1) (fun e => hy (by rw [e]; exact Finset.mem_insert_self _ _))
    have h3 : symmDiff X (insert y (X.erase x)) ⊆ {x, y} := by
      intro u hu
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton] at hu ⊢
      tauto
    have h4 := Finset.card_le_card h3
    have h5 : ({x, y} : Finset (Fin (2 * r))).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨M, hM, _⟩ := exists_sparsePaving hsep2 hne
  exact ⟨hr2, _, M, hM, fun X hX Y hY hne => hsep X (Finset.mem_coe.1 hX) Y (Finset.mem_coe.1 hY) hne,
    not_sbro_of_hitting hr2 hM hsep2 fun σ hσ => hhit σ hσ⟩

/-- **Corollary 9.1.** For all large `r` there is a matroid of rank `r` on `2r` elements that has the
Kőnig property and is not strongly base reorderable. -/
theorem exists_konig_not_sbro : ∃ r₀, ∀ r ≥ r₀, ∃ M : Matroid (Fin (2 * r)),
    (∀ B, M.IsBase B → B.ncard = r) ∧ Konig M ∧ ¬ SBRO M := by
  obtain ⟨r₀, hr₀⟩ := exists_sparsePaving_not_sbro 5 (by norm_num)
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨_, H, M, hM, hsep, hS⟩ := hr₀ r hr
  refine ⟨M, fun B hB => ?_, hM.konig fun X hX Y hY hne => ?_, hS⟩
  · have : B = ((Set.toFinite B).toFinset : Set (Fin (2 * r))) := (Set.Finite.coe_toFinset _).symm
    rw [this] at hB ⊢
    rw [Set.ncard_coe_finset]; exact ((hM _).1 hB).1
  · have := hsep X hX Y hY hne; omega

/-- An excluded minor for the class of strongly base reorderable matroids. -/
def IsExcludedMinorSBRO {T : Type} [DecidableEq T] (Q : Matroid T) : Prop :=
  ¬ SBRO Q ∧ ∀ N, N <m Q → SBRO N

/-- **Theorem 8.** For every `d` there is an excluded minor of rank greater than `d` for the class of
strongly base reorderable matroids. In particular the class has infinitely many excluded minors. -/
theorem exists_excludedMinor (d : ℕ) : ∃ (n : ℕ) (Q : Matroid (Fin n)), IsExcludedMinorSBRO Q ∧
    ∀ B, Q.IsBase B → d < B.ncard := by
  obtain ⟨r₀, hr₀⟩ := exists_sparsePaving_not_sbro (d + 1) (by omega)
  obtain ⟨_, H, M, hM, hsep, hS⟩ := hr₀ r₀ le_rfl
  -- a minor that is not strongly base reorderable, with the fewest elements
  let P : ℕ → Prop := fun k => ∃ Q : Matroid (Fin (2 * r₀)), Q ≤m M ∧ ¬ SBRO Q ∧ Q.E.ncard = k
  have hP : ∃ k, P k := ⟨_, M, Matroid.IsMinor.refl, hS, rfl⟩
  classical
  obtain ⟨Q, hQ, hQS, hQk⟩ := Nat.find_spec hP
  refine ⟨2 * r₀, Q, ⟨hQS, fun N hN => ?_⟩, fun B hB => ?_⟩
  · by_contra hNS
    refine Nat.find_min hP (m := N.E.ncard) ?_ ⟨N, hN.isMinor.trans hQ, hNS, rfl⟩
    rw [← hQk]; exact Set.ncard_lt_ncard hN.ssubset (Set.toFinite _)
  · by_contra hcon
    refine hQS (sbro_of_minor (d := d + 1) hM hsep hQ hB (by omega))

end Trailcore
