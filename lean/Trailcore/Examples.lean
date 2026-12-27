import Trailcore.Cores

/-!
# Examples

* `O₁_properties`, `O₂_properties` (Computation 6.3): two matroids of rank four that are strongly base reorderable and
  not base-orderable.
* `relation_unique`, `relation_gluing` (Computation 15.1): for complement-closed relations that do not come from
  matroids the absence of a universally invalid pairing does not suffice.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

variable {k : ℕ} [NeZero k] {L : List ℕ}

/-- A matroid with `2 r` elements and rank `r` is strongly base reorderable if all block minors with nonempty
contraction set are reducible and some pairing of the ground set is universally valid. -/
theorem sbro_of_full (h : listOk k L = true) {r : ℕ} (hk : k = 2 * r)
    (hr : allB (fun X => (pop k X).beq r) L = true) (hm : minorsOk k r L = true) (σ : Fin k → Fin k)
    (h1 : ∀ p, σ (σ p) = p) (h2 : ∀ p, σ p ≠ p)
    (h3 : ∀ X < 2 ^ k, (∀ p : Fin k, X.testBit p = !X.testBit (σ p)) → X ∈ L) : SBRO (listMatroid k L h) := by
  have hr' : ∀ X ∈ L, pop k X = r := fun X hX => Nat.eq_of_beq_eq_true (allB_iff.1 hr X hX)
  have card : ∀ {B : Finset (Fin k)}, (listMatroid k L h).IsBase (B : Set (Fin k)) → #B = r := fun {B} hB => by
    obtain ⟨X, hX, rfl⟩ := exists_mask' B
    rw [card_mset_lab]; exact hr' X ((listMatroid_isBase h hX).1 hB)
  rw [sbro_iff_reducible]
  intro B B' hB hB'
  by_cases hne : (B ∩ B').Nonempty
  · exact proper_of_ok h hr' hm hB hB' hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hu : symmDiff B B' = univ := by
    apply eq_univ_of_card
    have h4 := card_union_add_card_inter B B'
    rw [hne, card_empty, card hB, card hB'] at h4
    rw [show symmDiff B B' = B ∪ B' by rw [symmDiff_eq_sup_sdiff_inf]; change (B ∪ B') \ (B ∩ B') = _; rw [hne, sdiff_empty],
      Fintype.card_fin]
    omega
  have key : ∀ X : Finset (Fin k), (∀ p, p ∈ X ↔ σ p ∉ X) → (listMatroid k L h).IsBase (X : Set (Fin k)) := by
    intro X hX
    obtain ⟨Y, hY, rfl⟩ := exists_mask' X
    refine (listMatroid_isBase h hY).2 (h3 Y hY fun p => ?_)
    have mem : ∀ p : Fin k, p ∈ mset (lab k) k Y ↔ Y.testBit p = true := fun p => by
      have := (labels_lab k).mem_mset_apply (X := Y) p.2
      rwa [show lab k (p : ℕ) = p from Fin.ext (Nat.mod_eq_of_lt p.2)] at this
    have h4 := hX p
    rw [mem, mem] at h4
    revert h4; cases Y.testBit p <;> cases Y.testBit (σ p) <;> simp
  refine ⟨σ, by simp [hu], fun p _ => h1 p, fun p _ => h2 p, fun X _ hX => ⟨by simp [hu], ?_, ?_⟩⟩
  · rw [hne, empty_union]; exact key X fun p => hX p (by simp [hu])
  · rw [hne, empty_union, hu]
    refine key _ fun p => ?_
    have := hX p (by simp [hu])
    simp only [mem_sdiff, mem_univ, true_and, not_not]; tauto

/-- A violation of Hall's condition: the elements of `xs` in one basis can only be exchanged with elements of `ys` in a
second one, and `ys` is shorter. -/
theorem not_baseOrderable_of_ok (h : listOk k L = true) {A B : ℕ} {xs ys : List ℕ} (hAB : A ∈ L ∧ B ∈ L)
    (hxs : xs.Nodup ∧ ys.length < xs.length ∧ ∀ a ∈ xs, a < k ∧ A.testBit a = true ∧ B.testBit a = false)
    (hy : ∀ b < k, b ∈ ys ∨ B.testBit b = false ∨ A.testBit b = true ∨ ∀ a ∈ xs,
      (A ^^^ (1 <<< a)) ||| (1 <<< b) ∉ L ∨ (B ^^^ (1 <<< b)) ||| (1 <<< a) ∉ L) : ¬ BaseOrderable (listMatroid k L h) := by
  intro hb
  obtain ⟨hA, hB⟩ := hAB
  obtain ⟨hnd, hlen, hx⟩ := hxs
  have mem := fun {X i : ℕ} (hi : i < k) => (labels_lab k).mem_mset_apply (X := X) hi
  have hinj := (labels_lab k).inj
  have hAk := (listOk_iff h).2.1 A hA
  have hBk := (listOk_iff h).2.1 B hB
  obtain ⟨φ, hφ, hex⟩ := hb _ _ ((listMatroid_isBase h hAk).2 hA) ((listMatroid_isBase h hBk).2 hB)
  have haD : ∀ a ∈ xs, lab k a ∈ mset (lab k) k A \ mset (lab k) k B := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := hx a ha
    exact mem_sdiff.2 ⟨(mem h1).2 h2, by rw [mem h1, h3]; simp⟩
  have key : ∀ a ∈ xs, φ (lab k a) ∈ ys.toFinset.image (lab k) := by
    intro a ha
    obtain ⟨hak, h1, h2⟩ := hx a ha
    have h3 : φ (lab k a) ∈ mset (lab k) k B \ mset (lab k) k A := by exact_mod_cast hφ.mapsTo (by exact_mod_cast haD a ha)
    obtain ⟨b, hbk, hb⟩ := (labels_lab k).exists_lt (mem_univ (φ (lab k a)))
    rw [← hb] at h3 ⊢
    obtain ⟨h4, h5⟩ := mem_sdiff.1 h3
    rw [mem hbk] at h4 h5
    by_contra hne
    have h6 := (((hy b hbk).resolve_left fun h => hne (mem_image.2 ⟨b, List.mem_toFinset.2 h, rfl⟩)).resolve_left
      (by rw [h4]; simp)).resolve_left h5 a ha
    obtain ⟨h7, h8⟩ := hex _ (haD a ha)
    rw [← hb] at h7 h8
    -- the masks of the exchanged sets
    have conv : ∀ {X a b : ℕ}, X < 2 ^ k → a < k → b < k → X.testBit a = true → X.testBit b = false →
        (listMatroid k L h).IsBase ((insert (lab k b) ((mset (lab k) k X).erase (lab k a)) : Finset (Fin k)) : Set (Fin k)) →
        (X ^^^ (1 <<< a)) ||| (1 <<< b) ∈ L := by
      intro X a b hX ha hb hXa hXb hB
      have hlt : (X ^^^ (1 <<< a)) ||| (1 <<< b) < 2 ^ k := by
        refine Nat.or_lt_two_pow (Nat.xor_lt_two_pow hX ?_) ?_ <;> rw [Nat.one_shiftLeft] <;>
          exact Nat.pow_lt_pow_right (by norm_num) (by assumption)
      refine (listMatroid_isBase h hlt).1 ?_
      rwa [mset_exchange (labels_lab k) ha hb hXa hXb]
    rcases h6 with h6 | h6
    · exact h6 (conv hAk hak hbk h1 (by simpa using h5) h7)
    · exact h6 (conv hBk hbk hak h4 h2 h8)
  have h1 : #(xs.toFinset.image (lab k)) ≤ #(ys.toFinset.image (lab k)) := by
    refine card_le_card_of_injOn φ (fun p hp => ?_) (hφ.injOn.mono fun p hp => ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      exact mem_coe.2 (key a (List.mem_toFinset.1 ha))
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hp)
      exact mem_coe.2 (haD a (List.mem_toFinset.1 ha))
  rw [card_image_of_injOn (hinj.mono fun a ha => (hx a (List.mem_toFinset.1 (mem_coe.1 ha))).1),
    List.toFinset_card_of_nodup hnd] at h1
  have h2 := (card_image_le (s := ys.toFinset) (f := lab k)).trans (List.toFinset_card_le ys)
  omega

/-- The bases of `O₁`. -/
def basesO₁ : List ℕ :=
  [15, 23, 27, 29, 30, 43, 45, 46, 51, 53, 54, 58, 60, 75, 77, 83, 85, 90, 92, 106, 108, 114, 116, 135, 139, 141,
   142, 147, 150, 153, 154, 156, 163, 165, 166, 169, 172, 177, 178, 180, 184, 195, 197, 201, 202, 204, 209, 210,
   212, 216, 226, 228, 232, 240]

theorem basesO₁_ok : listOk 8 basesO₁ = true := by decide +kernel

/-- The matroid `O₁`. -/
noncomputable def O₁ : Matroid (Fin 8) := listMatroid 8 basesO₁ basesO₁_ok

/-- `O₁` is strongly base reorderable, and hence has the Kőnig property, but it is not base-orderable. -/
theorem O₁_properties : SBRO O₁ ∧ Konig O₁ ∧ ¬ BaseOrderable O₁ := by
  have h : SBRO O₁ := sbro_of_full (r := 4) basesO₁_ok rfl (by decide +kernel) (by decide +kernel) ![4, 2, 1, 7, 0, 6, 5, 3]
    (by decide) (by decide) (by decide +kernel)
  exact ⟨h, h.konig, not_baseOrderable_of_ok basesO₁_ok (A := 209) (B := 46) (xs := [6, 7]) (ys := [1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The bases of `O₂`. -/
def basesO₂ : List ℕ :=
  [15, 23, 29, 30, 39, 43, 45, 46, 51, 53, 54, 57, 58, 60, 71, 77, 78, 85, 86, 92, 99, 105, 106, 113, 114, 120, 135,
   139, 141, 142, 147, 149, 150, 153, 154, 165, 166, 169, 170, 172, 177, 178, 180, 184, 195, 197, 198, 201, 202,
   204, 209, 210, 212, 216, 225, 226, 232, 240]

theorem basesO₂_ok : listOk 8 basesO₂ = true := by decide +kernel

/-- The matroid `O₂`. -/
noncomputable def O₂ : Matroid (Fin 8) := listMatroid 8 basesO₂ basesO₂_ok

/-- `O₂` is strongly base reorderable, and hence has the Kőnig property, but it is not base-orderable. -/
theorem O₂_properties : SBRO O₂ ∧ Konig O₂ ∧ ¬ BaseOrderable O₂ := by
  have h : SBRO O₂ := sbro_of_full (r := 4) basesO₂_ok rfl (by decide +kernel) (by decide +kernel) ![1, 0, 5, 4, 3, 2, 7, 6]
    (by decide) (by decide) (by decide +kernel)
  exact ⟨h, h.konig, not_baseOrderable_of_ok basesO₂_ok (A := 195) (B := 60) (xs := [6, 7]) (ys := [2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-! ### Relations on six ports -/

/-- The three-element subsets of `{0, …, 5}` that contain `0`, as bit masks. -/
def halves : List ℕ := [7, 11, 13, 19, 21, 25, 35, 37, 41, 49]

/-- The complement-closed relation with number `c < 1024`: the sets in `halves` selected by the bits of `c` and their
complements, as a characteristic number. -/
noncomputable def relMask (c : ℕ) : ℕ :=
  union (((List.range 10).filter fun i => c.testBit i).flatMap fun i => [halves.getD i 0, 63 ^^^ halves.getD i 0])

/-- The transversals of the pairings of `{0, …, 5}`. -/
def pairings6 : List (List ℕ) :=
  [(1, 2, 3, 4, 5), (1, 2, 4, 3, 5), (1, 2, 5, 3, 4), (2, 1, 3, 4, 5), (2, 1, 4, 3, 5), (2, 1, 5, 3, 4), (3, 1, 2, 4, 5),
    (3, 1, 4, 2, 5), (3, 1, 5, 2, 4), (4, 1, 2, 3, 5), (4, 1, 3, 2, 5), (4, 1, 5, 2, 3), (5, 1, 2, 3, 4), (5, 1, 3, 2, 4),
    (5, 1, 4, 2, 3)].map fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      ([0, p.1].flatMap fun a => [p.2.1, p.2.2.1].flatMap fun b => [p.2.2.2.1, p.2.2.2.2].map fun c =>
        (1 <<< a) ||| (1 <<< b) ||| (1 <<< c))

/-- The image of a relation under a permutation of the ports. -/
noncomputable def imageMask (g : List ℕ) (R : ℕ) : ℕ :=
  union (((List.range 64).filter fun X => R.testBit X).map fun X =>
    (((List.range 6).filter fun i => X.testBit i).map fun i => 1 <<< (g.getD i 0)).foldr (· ||| ·) 0)

/-- The relation with number 87. -/
noncomputable def relationR : ℕ := relMask 87

/-- The numbers of its images, with permutations. -/
def relationImages : List (ℕ × List ℕ) :=
  [(87, [0, 1, 2, 3, 4, 5]), (93, [0, 1, 2, 4, 3, 5]), (103, [0, 1, 3, 2, 4, 5]), (110, [0, 1, 3, 4, 2, 5]),
   (121, [0, 1, 4, 2, 3, 5]), (122, [0, 1, 4, 3, 2, 5]), (143, [0, 1, 2, 3, 5, 4]), (155, [0, 1, 2, 4, 5, 3]),
   (167, [0, 2, 3, 1, 4, 5]), (182, [0, 2, 3, 4, 1, 5]), (185, [0, 2, 4, 1, 3, 5]), (188, [0, 2, 4, 3, 1, 5]),
   (205, [0, 1, 2, 5, 3, 4]), (211, [0, 1, 2, 5, 4, 3]), (236, [1, 4, 5, 0, 2, 3]), (242, [1, 3, 5, 0, 2, 4]),
   (271, [0, 1, 3, 2, 5, 4]), (279, [0, 2, 3, 1, 5, 4]), (299, [0, 1, 3, 4, 5, 2]), (309, [0, 2, 3, 4, 5, 1]),
   (314, [0, 3, 4, 1, 2, 5]), (316, [0, 3, 4, 2, 1, 5]), (334, [0, 1, 3, 5, 2, 4]), (348, [1, 4, 5, 0, 3, 2]),
   (355, [0, 1, 3, 5, 4, 2]), (369, [1, 2, 5, 0, 3, 4]), (406, [0, 2, 3, 5, 1, 4]), (410, [1, 3, 4, 0, 2, 5]),
   (421, [0, 2, 3, 5, 4, 1]), (425, [1, 2, 4, 0, 3, 5]), (457, [0, 1, 5, 2, 3, 4]), (458, [0, 1, 5, 3, 2, 4]),
   (465, [0, 2, 5, 1, 3, 4]), (468, [0, 2, 5, 3, 1, 4]), (482, [0, 3, 5, 1, 2, 4]), (484, [0, 3, 5, 2, 1, 4]),
   (539, [0, 1, 4, 2, 5, 3]), (541, [0, 2, 4, 1, 5, 3]), (555, [0, 1, 4, 3, 5, 2]), (558, [0, 3, 4, 1, 5, 2]),
   (565, [0, 2, 4, 3, 5, 1]), (566, [0, 3, 4, 2, 5, 1]), (598, [1, 3, 5, 0, 4, 2]), (602, [0, 1, 4, 5, 2, 3]),
   (613, [1, 2, 5, 0, 4, 3]), (617, [0, 1, 4, 5, 3, 2]), (654, [1, 3, 4, 0, 5, 2]), (668, [0, 2, 4, 5, 1, 3]),
   (675, [1, 2, 3, 0, 4, 5]), (689, [0, 2, 4, 5, 3, 1]), (707, [0, 1, 5, 2, 4, 3]), (709, [0, 2, 5, 1, 4, 3]),
   (714, [0, 1, 5, 4, 2, 3]), (724, [0, 2, 5, 4, 1, 3]), (744, [0, 4, 5, 1, 2, 3]), (752, [0, 4, 5, 2, 1, 3]),
   (781, [1, 2, 4, 0, 5, 3]), (787, [1, 2, 3, 0, 5, 4]), (812, [0, 3, 4, 5, 1, 2]), (818, [0, 3, 4, 5, 2, 1]),
   (835, [0, 1, 5, 3, 4, 2]), (838, [0, 3, 5, 1, 4, 2]), (841, [0, 1, 5, 4, 3, 2]), (856, [0, 4, 5, 1, 3, 2]),
   (868, [0, 3, 5, 4, 1, 2]), (880, [0, 4, 5, 3, 1, 2]), (901, [0, 2, 5, 3, 4, 1]), (902, [0, 3, 5, 2, 4, 1]),
   (913, [0, 2, 5, 4, 3, 1]), (920, [0, 4, 5, 2, 3, 1]), (930, [0, 3, 5, 4, 2, 1]), (936, [0, 4, 5, 3, 2, 1])]

/-- **Computation 15.1, first part.** Every complement-closed relation of three-element subsets of a set with six
elements has a universally valid pairing, or a universally invalid pairing, or is an image of `relationR` under a
permutation. -/
theorem relation_unique : ∀ c < 1024, (∃ P ∈ pairings6, ∀ X ∈ P, (relMask c).testBit X = true) ∨
    (∃ P ∈ pairings6, ∀ X ∈ P, (relMask c).testBit X = false) ∨
    ∃ g, (c, g) ∈ relationImages := by
  have h : ∀ c < 1024, (∃ P ∈ pairings6, ∀ X ∈ P, (relMask c).testBit X = true) ∨
      (∃ P ∈ pairings6, ∀ X ∈ P, (relMask c).testBit X = false) ∨ c ∈ relationImages.map Prod.fst := by decide +kernel
  intro c hc
  refine (h c hc).imp id (Or.imp id fun h => ?_)
  obtain ⟨⟨c', g⟩, h1, rfl⟩ := List.mem_map.1 h
  exact ⟨g, h1⟩

/-- The listed permutations map `relationR` to the relations with the listed numbers. -/
theorem relationImages_spec : ∀ p ∈ relationImages, p.2.Perm (List.range 6) ∧ imageMask p.2 relationR = relMask p.1 := by
  decide +kernel

/-- **Computation 15.1, second part.** The relation `relationR` has neither a universally valid nor a universally
invalid pairing. Two copies of it, where the port `i` of the first is linked to the port `π i` of the second, have no
proper colouring: no member of the relation is mapped by `π` to the complement of a member. -/
theorem relation_gluing : (∀ P ∈ pairings6, ∃ X ∈ P, (relationR).testBit X = false) ∧
    (∀ P ∈ pairings6, ∃ X ∈ P, (relationR).testBit X = true) ∧ relationR &&& imageMask [0, 4, 5, 3, 2, 1] relationR = 0 := by
  decide +kernel

end Trailcore
