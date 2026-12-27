import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Bases of minors

The bases of a minor `N` of a matroid `M` on a finite type are the sets `X` in the ground set of `N` for
which `X ∪ K` is a basis of `M`, for one fixed set `K`.
-/

namespace Trailcore

open scoped Matroid

variable {T : Type*} [Finite T]

theorem exists_basis_delete (M : Matroid T) (D : Set T) :
    ∃ K ⊆ D ∩ M.E, ∀ X, (M ＼ D).IsBase X ↔ X ⊆ M.E \ D ∧ M.IsBase (X ∪ K) := by
  obtain ⟨A, hA⟩ := (M ＼ D).exists_isBase
  have hA' : M.IsBasis A (M.E \ D) := Matroid.delete_isBase_iff.1 hA
  obtain ⟨B, hB, hAB⟩ := hA'.indep.exists_isBase_superset
  have hAD : Disjoint A D := (Set.subset_sdiff.1 hA'.subset).2
  -- the base meets `M.E \ D` only in `A`
  have hBA : B \ A ⊆ D := by
    rintro x ⟨hxB, hxA⟩
    by_contra hxD
    have h1 : insert x A ⊆ B := Set.insert_subset hxB hAB
    have := hA'.eq_of_subset_indep (hB.indep.subset h1) (Set.subset_insert x A)
      (Set.insert_subset ⟨hB.subset_ground hxB, hxD⟩ hA'.subset)
    exact hxA (this ▸ Set.mem_insert x A)
  have hAK : A ∪ B \ A = B := Set.union_sdiff_cancel hAB
  have hcardK : ∀ X, X ⊆ M.E \ D → (X ∪ B \ A).ncard = X.ncard + (B \ A).ncard := by
    intro X hX
    refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
    exact Set.disjoint_of_subset_right hBA (Set.subset_sdiff.1 hX).2
  have hBcard : B.ncard = A.ncard + (B \ A).ncard := by rw [← hcardK A hA'.subset, hAK]
  refine ⟨B \ A, Set.subset_inter hBA (Set.sdiff_subset.trans hB.subset_ground), fun X => ⟨fun hX => ?_, fun ⟨hX, hXB⟩ => ?_⟩⟩
  · have hX' : M.IsBasis X (M.E \ D) := Matroid.delete_isBase_iff.1 hX
    refine ⟨hX'.subset, ?_⟩
    have hE : X ∪ B \ A ⊆ M.E :=
      Set.union_subset hX'.indep.subset_ground (Set.sdiff_subset.trans hB.subset_ground)
    have hsp : M.Spanning (X ∪ B \ A) := by
      refine (Matroid.spanning_iff_ground_subset_closure hE).2 ?_
      rw [← hB.closure_eq]
      refine M.closure_subset_closure_of_subset_closure ?_
      intro x hx
      by_cases hxA : x ∈ A
      · have h1 : x ∈ M.closure X := hX'.subset_closure (hA'.subset hxA)
        exact M.closure_subset_closure Set.subset_union_left h1
      · exact M.mem_closure_of_mem (.inr ⟨hx, hxA⟩) hE
    obtain ⟨B', hB', hsub⟩ := hsp.exists_isBase_subset
    have h1 : X.ncard = A.ncard := hX.ncard_eq_ncard_of_isBase hA
    have h2 : (X ∪ B \ A).ncard = B'.ncard := by
      rw [hcardK X hX'.subset, h1, ← hBcard, hB.ncard_eq_ncard_of_isBase hB']
    rw [← Set.eq_of_subset_of_ncard_le hsub h2.le (Set.toFinite _)]
    exact hB'
  · have hXi : (M ＼ D).Indep X := by
      rw [Matroid.delete_indep_iff]
      exact ⟨hXB.indep.subset Set.subset_union_left, (Set.subset_sdiff.1 hX).2⟩
    obtain ⟨X', hX', hsub⟩ := hXi.exists_isBase_superset
    have h1 : X'.ncard = A.ncard := hX'.ncard_eq_ncard_of_isBase hA
    have h2 : X.ncard = A.ncard := by
      have := hXB.ncard_eq_ncard_of_isBase hB
      rw [hcardK X hX, hBcard] at this; omega
    rw [Set.eq_of_subset_of_ncard_le hsub (h1.trans h2.symm).le (Set.toFinite _)]
    exact hX'

theorem exists_basis_contract (M : Matroid T) (C : Set T) :
    ∃ K ⊆ C ∩ M.E, ∀ X, (M ／ C).IsBase X ↔ X ⊆ M.E \ C ∧ M.IsBase (X ∪ K) := by
  obtain ⟨K, hK, h⟩ := exists_basis_delete M✶ C
  refine ⟨(C ∩ M.E) \ K, Set.sdiff_subset, fun X => ?_⟩
  rw [← Matroid.dual_delete_dual, Matroid.dual_isBase_iff', Matroid.delete_ground, Matroid.dual_ground, h]
  rw [Matroid.dual_isBase_iff']
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h4, ?_⟩
    convert h2 using 1
    ext x
    have := @h4 x
    have := @hK x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at *; tauto
  · rintro ⟨h4, h2⟩
    refine ⟨⟨by rw [Matroid.dual_ground]; exact Set.sdiff_subset, ?_, ?_⟩, h4⟩
    · convert h2 using 1
      ext x
      have := @h4 x
      have := @hK x
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff] at *; tauto
    · exact Set.union_subset (Set.sdiff_subset.trans Set.sdiff_subset) fun x hx => (hK hx).2

/-- **Bases of a minor.** -/
theorem exists_basis_minor {M N : Matroid T} (h : N ≤m M) :
    ∃ K, Disjoint K N.E ∧ ∀ X, N.IsBase X ↔ X ⊆ N.E ∧ M.IsBase (X ∪ K) := by
  obtain ⟨C, D, rfl⟩ := h
  obtain ⟨K₁, hK₁, h₁⟩ := exists_basis_contract M C
  obtain ⟨K₂, hK₂, h₂⟩ := exists_basis_delete (M ／ C) D
  refine ⟨K₁ ∪ K₂, ?_, fun X => ?_⟩
  · rw [Matroid.delete_ground, Matroid.contract_ground, Set.disjoint_left]
    rintro x (hx | hx) h
    · exact h.1.2 (hK₁ hx).1
    · exact h.2 (hK₂ hx).1
  · rw [h₂, h₁, Matroid.delete_ground, Matroid.contract_ground]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      rwa [Set.union_comm K₁, ← Set.union_assoc]
    · rintro ⟨h1, h2⟩
      rw [Set.union_comm K₁, ← Set.union_assoc] at h2
      exact ⟨h1, Set.union_subset (h1.trans Set.sdiff_subset) fun x hx => (hK₂ hx).2, h2⟩

end Trailcore
