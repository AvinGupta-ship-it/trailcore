import Trailcore.Rules

/-!
# Blocks of rank at most four

The matroids `M(K₄)` and `J`, and Theorem 6: an irreducible block of rank at most four has a minor
isomorphic to `M(K₄)` or `J`. The finite statement is proved by refutations that the kernel checks.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

/-- The spanning trees of `K₄` and the four triangles. The edges `01, 02, 03, 12, 13, 23` have the numbers
`0, …, 5`. -/
def patK4 : Pattern := ⟨6, [7, 19, 35, 13, 37, 25, 41, 49, 14, 22, 26, 42, 50, 28, 44, 52], [11, 21, 38, 56]⟩

/-- The bases of `J` and the other sets with four elements. -/
def patJ : Pattern := ⟨8, [15, 23, 135, 27, 75, 83, 147, 195, 29, 45, 53, 149, 165, 57, 89, 105, 113, 177, 209, 225,
  46, 78, 142, 54, 86, 150, 166, 198, 58, 90, 154, 106, 202, 114, 178, 210, 226, 60, 92, 156, 108, 172, 116, 180,
  212, 228, 120, 184, 216, 232], [30, 39, 43, 51, 71, 77, 85, 99, 101, 102, 139, 141, 153, 163, 169, 170, 197, 201,
  204, 240]⟩

instance : NeZero patK4.size := ⟨by decide⟩
instance : NeZero patJ.size := ⟨by decide⟩

theorem patK4_ok : listOk patK4.size patK4.ins = true := by decide +kernel
theorem patJ_ok : listOk patJ.size patJ.ins = true := by decide +kernel

/-- The cycle matroid of the complete graph with four vertices. -/
noncomputable def MK4 : Matroid (Fin 6) := listMatroid patK4.size patK4.ins patK4_ok

/-- The matroid `J`. -/
noncomputable def MJ : Matroid (Fin 8) := listMatroid patJ.size patJ.ins patJ_ok

theorem MK4_describes : Describes patK4 MK4 (lab 6) univ 3 := describes_list patK4_ok (by decide +kernel)
theorem MJ_describes : Describes patJ MJ (lab 8) univ 4 := describes_list patJ_ok (by decide +kernel)

/-- The edges of `K₄` in the order used for `MK4`. -/
def edgeK4 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The nonbases with three elements in the list are the triangles: the sets of edges that avoid one
vertex. -/
theorem patK4_triangles : ∀ X ∈ patK4.outs, ∃ v : Fin 4, ∀ i : Fin 6,
    X.testBit i = true ↔ (edgeK4 i).1 ≠ v ∧ (edgeK4 i).2 ≠ v := by decide

/-- The matrix `[I | A]` over the field with three elements that represents `J`. -/
def matrixJ : Fin 4 → Fin 8 → ZMod 3 :=
  ![![1, 0, 0, 0, 0, 1, 1, 1], ![0, 1, 0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 0, 1]]

/-- Rules for blocks of rank `ρ` without universally valid pairing and without minors `M(K₄)`, `J`. -/
def smallRules (ρ : ℕ) (ord : List ℕ) : Rules := ⟨2 * ρ, [(1 <<< ρ) - 1, ((1 <<< ρ) - 1) <<< ρ], [patK4, patJ], true, ord, [], false⟩

load_refutation Rank1 "data/rank1.txt"
load_refutation Rank2 "data/rank2.txt"
load_refutation Rank3 "data/rank3.txt"
load_refutation Rank4 "data/rank4.txt"

/-- The order of the sets with four elements used in the refutation for rank four. -/
def ord4 : List ℕ := [23, 232, 27, 228, 29, 226, 30, 225, 39, 216, 43, 212, 45, 210, 46, 209, 71, 184, 75, 180, 77, 178,
  78, 177, 135, 120, 139, 116, 141, 114, 142, 113, 15, 240, 51, 204, 53, 202, 54, 201, 57, 198, 58, 197, 60, 195, 83,
  172, 85, 170, 86, 169, 89, 166, 90, 165, 92, 163, 99, 156, 101, 154, 102, 153, 105, 150, 106, 149, 108, 147]

theorem rank1_none (φ : ℕ → Prop) : ¬ Model (smallRules 1 []) φ :=
  Rules.no_model (gs := Rank1.gens) Rank1.refuted (by decide +kernel) (by decide +kernel) φ
theorem rank2_none (φ : ℕ → Prop) : ¬ Model (smallRules 2 []) φ :=
  Rules.no_model (gs := Rank2.gens) Rank2.refuted (by decide +kernel) (by decide +kernel) φ
theorem rank3_none (φ : ℕ → Prop) : ¬ Model (smallRules 3 []) φ :=
  Rules.no_model (gs := Rank3.gens) Rank3.refuted (by decide +kernel) (by decide +kernel) φ
theorem rank4_none (φ : ℕ → Prop) : ¬ Model (smallRules 4 ord4) φ :=
  Rules.no_model (gs := Rank4.gens) Rank4.refuted (by decide +kernel) (by decide +kernel) φ

/-- **Theorem 6, main step.** A block minor of rank at most four of a matroid without minors isomorphic to
`M(K₄)` and `J` has a universally valid pairing. -/
theorem exists_universallyValid {T : Type} [DecidableEq T] {M : Matroid T} (hK : ¬ HasMinorIso M MK4)
    (hJ : ¬ HasMinorIso M MJ) {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T))
    (hc : #(symmDiff B B') ≤ 8) : ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ := by
  by_contra hR
  have hZ : Disjoint (B ∩ B') (symmDiff B B') := by
    rw [disjoint_left]; intro t h1 h2
    rw [mem_inter] at h1; rw [mem_symmDiff] at h2; tauto
  have hSE : ((symmDiff B B' : Finset T) : Set T) ⊆ M.E := by
    intro t ht
    rcases mem_symmDiff.1 (mem_coe.1 ht) with h | h
    · exact hB.subset_ground h.1
    · exact hB'.subset_ground h.1
  -- the number of elements is even
  have h0 : #B = #B' := by
    have := hB.ncard_eq_ncard_of_isBase hB'
    rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
  have h1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
    rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
  have h2 := card_sdiff_add_card_inter B B'
  have h3 := card_sdiff_add_card_inter B' B
  rw [inter_comm] at h3
  obtain ⟨ρ, hρ⟩ : ∃ ρ, #(symmDiff B B') = 2 * ρ := ⟨#(B \ B'), by omega⟩
  have model : ∀ ord, 0 < ρ → ∃ φ, Model (smallRules ρ ord) φ := fun ord h => by
    refine exists_model (R := smallRules ρ ord) hB hB' h hρ rfl rfl (fun h => absurd h (by simp [smallRules])) (fun X hX => ?_) (fun _ => hR) fun P hP e he => ?_
    · simpa [smallRules] using hX
    · rcases (by simpa [smallRules] using hP : P = patK4 ∨ P = patJ) with rfl | rfl
      · exact fam_avoids MK4_describes he hZ hSE hK
      · exact fam_avoids MJ_describes he hZ hSE hJ
  have hρ4 : ρ ≤ 4 := by omega
  interval_cases ρ
  · -- no element: the empty pairing
    have : symmDiff B B' = ∅ := card_eq_zero.1 hρ
    have hBB : B = B' := symmDiff_eq_bot.1 this
    refine hR ⟨id, ?_⟩
    rw [this]
    refine ⟨by simp, by simp, by simp, fun X hX _ => ?_⟩
    obtain rfl := subset_empty.1 hX
    subst hBB
    exact ⟨empty_subset _, by simpa using hB, by simpa [symmDiff_self] using hB⟩
  · obtain ⟨φ, h⟩ := model [] (by norm_num); exact rank1_none φ h
  · obtain ⟨φ, h⟩ := model [] (by norm_num); exact rank2_none φ h
  · obtain ⟨φ, h⟩ := model [] (by norm_num); exact rank3_none φ h
  · obtain ⟨φ, h⟩ := model ord4 (by norm_num); exact rank4_none φ h

/-- A matroid all of whose block minors have rank at most four, without minors `M(K₄)` and `J`, is strongly
base reorderable. -/
theorem sbro_of_no_minor {T : Type} [DecidableEq T] {M : Matroid T} (hK : ¬ HasMinorIso M MK4)
    (hJ : ¬ HasMinorIso M MJ)
    (h : ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) → #(symmDiff B B') ≤ 8) : SBRO M :=
  sbro_iff_reducible.2 fun B B' hB hB' => exists_universallyValid hK hJ hB hB' (h B B' hB hB')

end Trailcore
