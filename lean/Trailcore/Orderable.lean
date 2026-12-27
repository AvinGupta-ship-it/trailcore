import Trailcore.Examples
import Trailcore.Failures
import Trailcore.Configurations

/-!
# Base-orderable matroids

* `BaseOrderable.minor`, `BaseOrderable.of_map`: base-orderability is closed under minors and isomorphism.
* `BaseOrderable.split_transversal` (Computation 12.2): no block minor of rank at most five of a base-orderable matroid has
  a universally invalid pairing. The six known obstructions are not base-orderable.
-/

namespace Trailcore

open Masks Finset
open scoped Matroid

variable {T : Type} [DecidableEq T]

/-- Base-orderability is closed under minors. -/
theorem BaseOrderable.minor [Finite T] {M N : Matroid T} (h : BaseOrderable M) (hN : N ≤m M) : BaseOrderable N := by
  obtain ⟨K, hd, hK⟩ := exists_basis_minor hN
  lift K to Finset T using Set.toFinite K
  have hdis : ∀ {B : Finset T}, N.IsBase (B : Set T) → ∀ t ∈ B, t ∉ K := fun hB t ht h' =>
    Set.disjoint_left.1 hd (mem_coe.2 h') (hB.subset_ground (mem_coe.2 ht))
  have lift : ∀ {B : Finset T}, N.IsBase (B : Set T) → M.IsBase ((B ∪ K : Finset T) : Set T) := fun hB => by
    rw [coe_union]; exact ((hK _).1 hB).2
  intro B B' hB hB'
  have hdiff : ∀ {B B' : Finset T}, N.IsBase (B : Set T) → (B ∪ K) \ (B' ∪ K) = B \ B' := fun {B B'} hB => by
    ext t
    have := hdis hB t
    simp only [mem_sdiff, mem_union]; tauto
  obtain ⟨φ, hφ, hex⟩ := h _ _ (lift hB) (lift hB')
  rw [hdiff hB, hdiff hB'] at hφ
  rw [hdiff hB] at hex
  refine ⟨φ, hφ, fun x hx => ?_⟩
  have hy : φ x ∈ B' \ B := by exact_mod_cast hφ.mapsTo (by exact_mod_cast hx)
  obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
  obtain ⟨hy1, hy2⟩ := mem_sdiff.1 hy
  have back : ∀ {B : Finset T} {a b : T}, N.IsBase (B : Set T) → a ∈ B → b ∈ N.E →
      M.IsBase ((insert b ((B ∪ K).erase a) : Finset T) : Set T) → N.IsBase ((insert b (B.erase a) : Finset T) : Set T) := by
    intro B a b hB ha hb h
    refine (hK _).2 ⟨?_, ?_⟩
    · rw [coe_insert]
      exact Set.insert_subset hb ((coe_subset.2 (erase_subset _ _)).trans hB.subset_ground)
    · convert h using 1
      ext t
      have := hdis hB a ha
      simp only [coe_insert, coe_erase, coe_union, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_coe]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr ⟨.inl h.1, h.2⟩
        · exact .inr ⟨.inr h, fun e => this (e ▸ h)⟩
      · rintro (h | ⟨h | h, h'⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨h, h'⟩)
        · exact .inr h
  obtain ⟨h1, h2⟩ := hex x hx
  exact ⟨back hB hx1 (hB'.subset_ground (mem_coe.2 hy1)) h1, back hB' hy1 (hB.subset_ground (mem_coe.2 hx1)) h2⟩

/-- Base-orderability is invariant under isomorphism. -/
theorem BaseOrderable.of_map {T' : Type} [DecidableEq T'] {N : Matroid T'} {f : T' → T} {hf : Set.InjOn f N.E}
    (h : BaseOrderable (N.map f hf)) : BaseOrderable N := by
  classical
  intro B B' hB hB'
  have inj : ∀ {a b : T'}, a ∈ N.E → b ∈ N.E → f a = f b → a = b := fun ha hb h => hf ha hb h
  have hBE := fun {t} (h : t ∈ B) => hB.subset_ground (mem_coe.2 h)
  have hBE' := fun {t} (h : t ∈ B') => hB'.subset_ground (mem_coe.2 h)
  have himg : ∀ {B : Finset T'}, N.IsBase (B : Set T') → (N.map f hf).IsBase ((B.image f : Finset T) : Set T) := fun hB => by
    rw [coe_image]; exact (Matroid.map_isBase_iff _ _ _).2 ⟨_, hB, rfl⟩
  obtain ⟨φ, hφ, hex⟩ := h _ _ (himg hB) (himg hB')
  have hD : ∀ {B B' : Finset T'}, (∀ t ∈ B, t ∈ N.E) → (∀ t ∈ B', t ∈ N.E) → B.image f \ B'.image f = (B \ B').image f := by
    intro B B' h1 h2
    ext t
    simp only [mem_sdiff, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h3⟩
      exact ⟨a, ⟨ha, fun h => h3 ⟨a, h, rfl⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h3⟩, rfl⟩
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro ⟨b, hb, h4⟩
      exact h3 (inj (h2 b hb) (h1 a ha) h4 ▸ hb)
  rw [hD (fun _ h => hBE h) (fun _ h => hBE' h), hD (fun _ h => hBE' h) (fun _ h => hBE h)] at hφ
  rw [hD (fun _ h => hBE h) (fun _ h => hBE' h)] at hex
  have hψ : ∀ x ∈ B \ B', ∃ y ∈ B' \ B, f y = φ (f x) := fun x hx => by
    have : φ (f x) ∈ (B' \ B).image f := by
      exact_mod_cast hφ.mapsTo (by exact_mod_cast mem_image_of_mem f hx)
    obtain ⟨y, hy, h⟩ := mem_image.1 this
    exact ⟨y, hy, h⟩
  choose! ψ hψ1 hψ2 using hψ
  have back : ∀ {B : Finset T'} {a b : T'}, (∀ t ∈ B, t ∈ N.E) → a ∈ B → b ∈ N.E →
      (N.map f hf).IsBase ((insert (f b) ((B.image f).erase (f a)) : Finset T) : Set T) →
      N.IsBase ((insert b (B.erase a) : Finset T') : Set T') := by
    intro B a b hBE ha hb h
    obtain ⟨C, hC, h1⟩ := (Matroid.map_isBase_iff _ _ _).1 h
    convert hC using 1
    have h2 : (insert (f b) ((B.image f).erase (f a)) : Finset T) = (insert b (B.erase a)).image f := by
      ext t
      simp only [mem_insert, mem_erase, mem_image]
      constructor
      · rintro (rfl | ⟨h3, c, hc, rfl⟩)
        · exact ⟨b, .inl rfl, rfl⟩
        · exact ⟨c, .inr ⟨fun e => h3 (e ▸ rfl), hc⟩, rfl⟩
      · rintro ⟨c, rfl | ⟨h3, hc⟩, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨fun e => h3 (inj (hBE c hc) (hBE a ha) e), c, hc, rfl⟩
    rw [h2, coe_image] at h1
    refine (hf.image_eq_image_iff ?_ hC.subset_ground).1 h1
    rw [coe_insert]
    exact Set.insert_subset hb fun t ht => hBE t (mem_erase.1 (mem_coe.1 ht)).2
  refine ⟨ψ, ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun y hy => ?_⟩, fun x hx => ?_⟩
  · exact mem_coe.2 (hψ1 x (mem_coe.1 hx))
  · have hx := mem_coe.1 hx
    have hy := mem_coe.1 hy
    have h1 := hψ2 x hx
    rw [h, hψ2 y hy] at h1
    exact inj (hBE (mem_sdiff.1 hx).1) (hBE (mem_sdiff.1 hy).1)
      (hφ.injOn (by exact_mod_cast mem_image_of_mem f hx) (by exact_mod_cast mem_image_of_mem f hy) h1.symm)
  · have hy := mem_coe.1 hy
    obtain ⟨t, ht, h1⟩ := hφ.surjOn (show f y ∈ (((B' \ B).image f : Finset T) : Set T) from mem_coe.2 (mem_image_of_mem f hy))
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    exact ⟨x, mem_coe.2 hx, inj (hBE' (mem_sdiff.1 (hψ1 x hx)).1) (hBE' (mem_sdiff.1 hy).1) ((hψ2 x hx).trans h1)⟩
  · obtain ⟨h1, h2⟩ := hex (f x) (mem_image_of_mem f hx)
    rw [← hψ2 x hx] at h1 h2
    have h3 := (mem_sdiff.1 hx).1
    have h4 := (mem_sdiff.1 (hψ1 x hx)).1
    exact ⟨back (fun _ h => hBE h) h3 (hBE' h4) h1, back (fun _ h => hBE' h) h4 (hBE h3) h2⟩

/-- A base-orderable matroid has no minor isomorphic to a matroid that is not base-orderable. -/
theorem BaseOrderable.not_hasMinorIso [Finite T] {T' : Type} [DecidableEq T'] {M : Matroid T} {N : Matroid T'}
    (h : BaseOrderable M) (hN : ¬ BaseOrderable N) : ¬ HasMinorIso M N := fun ⟨_, _, h'⟩ => hN (h.minor h').of_map

theorem MK4_not_baseOrderable : ¬ BaseOrderable MK4 :=
  not_baseOrderable_of_ok patK4_ok (A := 19) (B := 44) (xs := [1, 4]) (ys := [5]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem MJ_not_baseOrderable : ¬ BaseOrderable MJ :=
  not_baseOrderable_of_ok patJ_ok (A := 23) (B := 232) (xs := [0, 4]) (ys := [7]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem F1_not_baseOrderable : ¬ BaseOrderable F1 :=
  not_baseOrderable_of_ok basesF1_ok (A := 143) (B := 880) (xs := [1, 7]) (ys := [4]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem F2_not_baseOrderable : ¬ BaseOrderable F2 :=
  not_baseOrderable_of_ok basesF2_ok (A := 286) (B := 737) (xs := [3, 4]) (ys := [0]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem F3_not_baseOrderable : ¬ BaseOrderable F3 :=
  not_baseOrderable_of_ok basesF3_ok (A := 59) (B := 964) (xs := [0, 1, 3]) (ys := [2, 7]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem F4_not_baseOrderable : ¬ BaseOrderable F4 :=
  not_baseOrderable_of_ok basesF4_ok (A := 167) (B := 856) (xs := [0, 1, 2]) (ys := [8, 9]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- Two pairings of a finite set have a common transversal. -/
theorem exists_common_transversal {S : Finset T} {σ π : T → T} (h1 : ∀ p ∈ S, σ p ∈ S) (h2 : ∀ p ∈ S, σ (σ p) = p)
    (h3 : ∀ p ∈ S, σ p ≠ p) (g1 : ∀ p ∈ S, π p ∈ S) (g2 : ∀ p ∈ S, π (π p) = p) (g3 : ∀ p ∈ S, π p ≠ p) :
    ∃ X ⊆ S, (∀ p ∈ S, (p ∈ X ↔ σ p ∉ X)) ∧ ∀ p ∈ S, (p ∈ X ↔ π p ∉ X) := by
  let l : T → T := fun x => if x ∈ S then σ x else x
  have hl : ∀ x, l (l x) = x := fun x => by
    by_cases hx : x ∈ S
    · simp only [l, hx, ite_true, h1 x hx, h2 x hx]
    · simp only [l, hx, ite_false]
  obtain ⟨l', -, h5, h6, h7⟩ := contract_all π _ S rfl g1 g2 g3 l hl
  obtain ⟨a, -, h8, h9⟩ := h7 (fun _ => true) fun x hx => absurd
    (if h : x ∈ S then h5 x h else h6 x (by simp only [l, h, ite_false])) hx
  have key : ∀ {τ : T → T}, (∀ p ∈ S, τ p ∈ S) → (∀ p ∈ S, a p ≠ a (τ p)) →
      ∀ p ∈ S, (p ∈ S.filter (fun x => a x = true) ↔ τ p ∉ S.filter fun x => a x = true) := by
    intro τ h10 h11 p hp
    have := h11 p hp
    simp only [mem_filter, hp, h10 p hp, true_and]
    revert this; cases a p <;> cases a (τ p) <;> simp
  refine ⟨S.filter fun x => a x = true, filter_subset _ _, key h1 fun p hp => ?_, key g1 h9⟩
  have := h8 p
  simp only [l, hp, ite_true] at this
  exact this (h3 p hp)

/-- **Computation 12.2, consequence.** Every pairing of the ground set of a block minor of rank at most five of a
base-orderable matroid has a transversal that is a valid split. -/
theorem BaseOrderable.split_transversal [Finite T] {M : Matroid T} (h : BaseOrderable M) {B B' : Finset T}
    (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) (hc : #(symmDiff B B') ≤ 10) (σ : T → T)
    (hσ1 : ∀ p ∈ symmDiff B B', σ p ∈ symmDiff B B') (hσ2 : ∀ p ∈ symmDiff B B', σ (σ p) = p)
    (hσ3 : ∀ p ∈ symmDiff B B', σ p ≠ p) : ∃ X ∈ splits M B B', ∀ p ∈ symmDiff B B', (p ∈ X ↔ σ p ∉ X) := by
  have hK := h.not_hasMinorIso MK4_not_baseOrderable
  have hJ := h.not_hasMinorIso MJ_not_baseOrderable
  rcases Nat.lt_or_ge 8 #(symmDiff B B') with h8 | h8
  · have h9 : #(symmDiff B B') = 10 := by
      have h0 : #B = #B' := by
        have := hB.ncard_eq_ncard_of_isBase hB'
        rwa [Set.ncard_coe_finset, Set.ncard_coe_finset] at this
      have h1 : #(B \ B') + #(B' \ B) = #(symmDiff B B') := by
        rw [symmDiff_def]; exact (card_union_of_disjoint disjoint_sdiff_sdiff).symm
      have h2 := card_sdiff_add_card_inter B B'
      have h3 := card_sdiff_add_card_inter B' B
      rw [inter_comm] at h3
      omega
    exact exists_split_transversal hK hJ (h.not_hasMinorIso F1_not_baseOrderable) (h.not_hasMinorIso F2_not_baseOrderable)
      (h.not_hasMinorIso F3_not_baseOrderable) (h.not_hasMinorIso F4_not_baseOrderable) hB hB' h9 σ hσ1 hσ2 hσ3
  · obtain ⟨π, g1, g2, g3, g4⟩ := exists_universallyValid hK hJ hB hB' h8
    obtain ⟨X, hX, h9, h10⟩ := exists_common_transversal hσ1 hσ2 hσ3 g1 g2 g3
    exact ⟨X, g4 X hX h10, h9⟩

end Trailcore
