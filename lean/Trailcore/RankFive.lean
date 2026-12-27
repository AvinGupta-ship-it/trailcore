import Trailcore.Failures
import Trailcore.BOneToFour
import Trailcore.BFiveToNine
import Trailcore.BTen
import Trailcore.BEleven
import Trailcore.BTwelve

/-!
# Matroids of rank at most five

`konig_of_criticalList` is Corollary 13.5 with the completeness of the list in Computation 12.1 as a hypothesis, the
proposition `CriticalList`. This hypothesis is not proved here: it was established by programs whose proofs of
unsatisfiability were verified by an external checker.
-/

namespace Trailcore

open Finset

variable {T : Type} [DecidableEq T]

/-- A bijection of `Fin k` with `B ∆ B'` maps the bases of `N` whose complements are bases to the valid splits of `M` at
`B`, `B'`. -/
def HasRelation (M : Matroid T) (B B' : Finset T) {k : ℕ} (N : Matroid (Fin k)) : Prop :=
  ∃ g : Fin k ↪ T, univ.map g = symmDiff B B' ∧
    splits M B B' = mapFamily g {X | N.IsBase (X : Set (Fin k)) ∧ N.IsBase ((univ \ X : Finset (Fin k)) : Set (Fin k))}

/-- The relations for which the Kőnig property is not known. -/
noncomputable def openRelations : List (Matroid (Fin 10)) := [B1, B2, B3, B4, B5, B6, B7, B8, B9]

/-- **Computation 12.1** as a proposition. Let a block minor of rank five of a matroid without minors `M(K₄)` and `J` have a
valid split among the transversals of every pairing. Then it has at least the bases of an identically self-dual matroid, or its
valid splits form one of the relations `B₁, …, B₁₂`. -/
def CriticalList : Prop :=
  ∀ (T : Type) [DecidableEq T] (M : Matroid T) (B B' : Finset T), M.IsBase (B : Set T) → M.IsBase (B' : Set T) →
    #(symmDiff B B') = 10 → ¬ HasMinorIso M MK4 → ¬ HasMinorIso M MJ →
    (∀ σ : T → T, (∀ p ∈ symmDiff B B', σ p ∈ symmDiff B B') → (∀ p ∈ symmDiff B B', σ (σ p) = p) →
      (∀ p ∈ symmDiff B B', σ p ≠ p) → ∃ X ∈ splits M B B', ∀ p ∈ symmDiff B B', (p ∈ X ↔ σ p ∉ X)) →
    (∃ N : Matroid T, N.E = (symmDiff B B' : Finset T) ∧ (∀ X, N.IsBase X → N.IsBase (N.E \ X)) ∧
      ∀ X : Finset T, N.IsBase (X : Set T) → M.IsBase ((B ∩ B' ∪ X : Finset T) : Set T)) ∨
    ∃ N ∈ openRelations ++ [B10, B11, B12], HasRelation M B B' N

/-- A relation that belongs to a reroutable matroid contains a rerouting system. -/
theorem HasRelation.exists_rerouting {M : Matroid T} {B B' : Finset T} {k : ℕ} {N : Matroid (Fin k)}
    (h : HasRelation M B B' N) (hN : Reroutable N) (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) :
    ∃ C ⊆ splits M B B', IsRerouting (symmDiff B B') C := by
  obtain ⟨g, hS, hR⟩ := h
  have h1 := sdiff_mem_splits hB hB'
  rw [hR] at h1
  obtain ⟨X, ⟨hX, hX'⟩, -⟩ := h1
  obtain ⟨C, hC, hr⟩ := hN X (univ \ X) hX hX'
  have e1 : X ∩ (univ \ X) = ∅ := inter_sdiff_self _ _
  have e2 : symmDiff X (univ \ X) = univ := by ext t; simp only [mem_symmDiff, mem_sdiff, mem_univ]; tauto
  rw [e2] at hr
  refine ⟨mapFamily g C, ?_, by rw [← hS]; exact hr.map g⟩
  rintro _ ⟨Y, hY, rfl⟩
  obtain ⟨-, h2, h3⟩ := hC hY
  rw [e1, empty_union] at h2 h3
  rw [e2] at h3
  rw [hR]
  exact ⟨Y, ⟨h2, h3⟩, rfl⟩

/-- **Corollary 13.5.** Let `M` have rank at most five, corank at most five, or at most eleven elements. If `M` has no minor
isomorphic to `M(K₄)`, `J`, `F₁, …, F₄`, and no block minor with one of the relations `B₁, …, B₉`, then `M` has the Kőnig
property, provided that the list in Computation 12.1 is complete. -/
theorem konig_of_criticalList (hlist : CriticalList) [Finite T] {M : Matroid T}
    (h : (∃ B, M.IsBase B ∧ B.ncard ≤ 5) ∨ (∃ B, M.IsBase B ∧ (M.E \ B).ncard ≤ 5) ∨ M.E.ncard ≤ 11)
    (hK : ¬ HasMinorIso M MK4) (hJ : ¬ HasMinorIso M MJ) (h1 : ¬ HasMinorIso M F1) (h2 : ¬ HasMinorIso M F2)
    (h3 : ¬ HasMinorIso M F3) (h4 : ¬ HasMinorIso M F4)
    (hopen : ∀ N ∈ openRelations, ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) → ¬ HasRelation M B B' N) :
    Konig M := by
  refine Reroutable.konig fun B B' hB hB' => ?_
  have hs : #(symmDiff B B') ≤ 8 ∨ #(symmDiff B B') = 10 := by
    have h0 : #B = #B' := by
      have := hB.ncard_eq_ncard_of_isBase hB'
      rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
    have e1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
      rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
    have e2 := card_sdiff_add_card_inter B B'
    have e3 := card_sdiff_add_card_inter B' B
    rw [inter_comm] at e3
    rcases h with ⟨C, hC, e4⟩ | ⟨C, hC, e4⟩ | e4
    · have := hB.ncard_eq_ncard_of_isBase hC
      rw [Set.ncard_coe_finset] at this; omega
    · have e5 := hB.ncard_eq_ncard_of_isBase hC
      have e6 := Set.ncard_sdiff_add_ncard_of_subset hC.subset_ground (Set.toFinite _)
      have e7 := Set.ncard_sdiff_add_ncard_of_subset hB.subset_ground (Set.toFinite _)
      have e8 : #(B' \ B) ≤ (M.E \ (B : Set T)).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
        have := mem_sdiff.1 (mem_coe.1 ht)
        exact ⟨hB'.subset_ground this.1, this.2⟩
      omega
    · have e5 : #(symmDiff B B') ≤ M.E.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun t ht => ?_) (Set.toFinite _)
        rcases mem_symmDiff.1 (mem_coe.1 ht) with h | h
        · exact hB.subset_ground h.1
        · exact hB'.subset_ground h.1
      omega
  rcases hs with hs | hs
  · obtain ⟨σ, s1, s2, s3, s4⟩ := exists_universallyValid hK hJ hB hB' hs
    refine ⟨_, ?_, isRerouting_of_pairing _ σ s1 s2 s3⟩
    rintro X ⟨h5, h6⟩
    exact s4 X h5 h6
  · rcases hlist T M B B' hB hB' hs hK hJ (exists_split_transversal hK hJ h1 h2 h3 h4 hB hB' hs) with
      ⟨N, hE, hsd, hdom⟩ | ⟨N, hN, hR⟩
    · have hcore := isTrailCore_of_selfDual N _ hE hsd
      exact ⟨_, fun X hX => ⟨hcore.subset X hX, hdom X hX, hdom _ (hcore.compl X hX)⟩, hcore.isRerouting⟩
    · rcases List.mem_append.1 hN with hN | hN
      · exact absurd hR (hopen N hN B B' hB hB')
      · have hr : Reroutable N := by
          rcases (by simpa using hN : N = B10 ∨ N = B11 ∨ N = B12) with rfl | rfl | rfl
          · exact B10_reroutable
          · exact B11_reroutable
          · exact B12_reroutable
        exact hR.exists_rerouting hr hB hB'

end Trailcore
