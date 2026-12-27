import Trailcore.Clause
import Trailcore.Realise

/-!
# The two-colour problem is trivial or hard

Theorem 11. Let `M` be a connected matroid without the Kőnig property.

* `exists_broadcaster`: some system has four free slots `P 0, …, P 3` such that a solution exists and every solution
  satisfies `c (P 0) = c (P 1) ≠ c (P 2) = c (P 3)`. Chains of such systems copy a colour arbitrarily often.
* `system_reduction`: 2-colourability of 3-uniform hypergraphs reduces to the solvability of systems.
-/

namespace Trailcore

open Finset

variable {T : Type} [DecidableEq T] {M : Matroid T}

/-- The symmetric exchange property of bases. -/
theorem symm_exchange {B B' : Set T} (hB : M.IsBase B) (hB' : M.IsBase B') {p : T} (hp : p ∈ B) (hp' : p ∉ B') :
    ∃ q ∈ B', q ∉ B ∧ M.IsBase (insert q (B \ {p})) ∧ M.IsBase (insert p (B' \ {q})) := by
  have hpE := hB.subset_ground hp
  have hC := hB'.fundCircuit_isCircuit hpE hp'
  have h1 : p ∉ M.closure (B \ {p}) := hB.indep.notMem_closure_sdiff_of_mem hp
  obtain ⟨q, hqC, hq⟩ : ∃ q ∈ M.fundCircuit p B' \ {p}, q ∉ M.closure (B \ {p}) := by
    by_contra hcon
    push Not at hcon
    refine h1 ?_
    have h2 : M.fundCircuit p B' \ {p} ⊆ M.closure (B \ {p}) := hcon
    have h3 := M.closure_subset_closure h2
    rw [Matroid.closure_closure] at h3
    exact h3 (hC.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit p B'))
  obtain ⟨hqC, hqp⟩ := hqC
  have hqp : q ≠ p := hqp
  have hqB' : q ∈ B' := (M.fundCircuit_subset_insert p B' hqC).resolve_left hqp
  have hqB : q ∉ B := fun h => hq (M.subset_closure (B \ {p}) (Set.sdiff_subset.trans hB.subset_ground) ⟨h, hqp⟩)
  refine ⟨q, hqB', hqB, hB.exchange_base_of_notMem_closure hp hq (hB'.subset_ground hqB'), ?_⟩
  have h4 := (hB'.indep.mem_fundCircuit_iff (hB'.closure_eq ▸ hpE) hp').1 hqC
  have h5 : insert p B' \ {q} = insert p (B' \ {q}) := by
    ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h : t = p
    · subst h; simp [Ne.symm hqp]
    · simp [h]
  rw [h5] at h4
  exact hB'.exchange_isBase_of_indep hp' h4

/-- The valid splits of a pair of bases form a split family. -/
theorem isSplitFamily_splits {B B' : Finset T} (hB : M.IsBase (B : Set T)) (hB' : M.IsBase (B' : Set T)) :
    IsSplitFamily (symmDiff B B') (splits M B B') #(B \ B') := by
  have hZS : ∀ t, t ∈ symmDiff B B' → t ∉ B ∩ B' := fun t h h' => by
    simp only [mem_symmDiff, mem_inter] at h h'; tauto
  have hcompl : ∀ X ∈ splits M B B', symmDiff B B' \ X ∈ splits M B B' := by
    rintro X ⟨h1, h2, h3⟩
    exact ⟨sdiff_subset, h3, by rwa [Finset.sdiff_sdiff_eq_self h1]⟩
  refine ⟨⟨_, sdiff_mem_splits hB hB'⟩, fun X hX => hX.1, fun X hX => ?_, hcompl, fun X hX p hp => ?_⟩
  · have h1 := hX.2.1.ncard_eq_ncard_of_isBase hB
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, card_union_of_disjoint] at h1
    · have := card_sdiff_add_card_inter B B'; omega
    · rw [disjoint_left]; exact fun t h h' => hZS t (hX.1 h') h
  · obtain ⟨h1, h2, h3⟩ := hX
    have hpS := h1 hp
    have hpZ := hZS p hpS
    obtain ⟨q, hq, hq', h4, h5⟩ := symm_exchange h2 h3 (p := p) (mem_coe.2 (mem_union_right _ hp))
      (fun h => (mem_union.1 (mem_coe.1 h)).elim hpZ fun h => (mem_sdiff.1 h).2 hp)
    simp only [mem_coe, mem_union, mem_sdiff, not_or] at hq hq'
    have hqS : q ∈ symmDiff B B' ∧ q ∉ X := hq.resolve_left hq'.1
    have hqp : q ≠ p := fun h => hqS.2 (h ▸ hp)
    refine ⟨q, mem_sdiff.2 hqS, fun t ht => ?_, ?_, ?_⟩
    · rcases mem_insert.1 ht with rfl | ht
      · exact hqS.1
      · exact h1 (mem_erase.1 ht).2
    · convert h4 using 1
      ext t
      simp only [coe_union, coe_insert, coe_erase, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_coe]
      by_cases e : t = p
      · subst e; simp [hqp.symm, hpZ]
      · simp only [e, not_false_iff, and_true]; tauto
    · convert h5 using 1
      ext t
      simp only [coe_union, coe_insert, coe_erase, coe_sdiff, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff, mem_coe]
      by_cases e : t = p
      · subst e; simp [hqp.symm, hpS]
      · by_cases e' : t = q
        · subst e'; simp [e, hq'.1]
        · simp [e, e']

/-! ### Broadcasters -/

/-- A solvable system with four slots without links, two of which always have one colour and two the other. -/
structure Broadcaster (M : Matroid T) where
  /-- nodes -/
  W : Type
  /-- links -/
  ι : Type
  [finW : Finite W]
  [finι : Finite ι]
  /-- pairs of bases -/
  β : W → Pair M
  /-- first slots of the links -/
  p : ι → Port β
  /-- second slots of the links -/
  q : ι → Port β
  /-- the slots without links -/
  P : Fin 4 → Port β
  injective : Function.Injective (Sum.elim (Sum.elim p q) P)
  solvable : ∃ c, Solves β p q c
  rigid : ∀ c, Solves β p q c → c (P 0) = c (P 1) ∧ c (P 2) = c (P 3) ∧ c (P 0) ≠ c (P 2)

attribute [instance] Broadcaster.finW Broadcaster.finι

/-- A matroid that violates property `K_2` has a broadcaster. -/
theorem exists_broadcaster [Finite T] (h : ¬ KonigN (indepSys M) 2) : Nonempty (Broadcaster M) := by
  classical
  obtain ⟨W, ι, _, _, β, p, q, hpq, hno⟩ := exists_unsolvable h
  have := Fintype.ofFinite ι
  have : Fintype (Port β) := Fintype.ofFinite _
  -- a minimal set of links without solution
  let Q : Finset ι → Prop := fun I => ∃ c, Proper β c ∧ ∀ i ∈ I, c (p i) ≠ c (q i)
  obtain ⟨I, hI, hmin⟩ : ∃ I, ¬ Q I ∧ ∀ J, J ⊂ I → Q J := by
    by_contra hcon
    push Not at hcon
    have : ∀ I, Q I := fun I => by
      induction I using Finset.strongInduction with
      | H I ih => by_contra hI; obtain ⟨J, hJ, hJ'⟩ := hcon I hI; exact hJ' (ih J hJ)
    obtain ⟨c, h1, h2⟩ := this univ
    exact hno ⟨c, h1, fun i => h2 i (mem_univ i)⟩
  obtain ⟨i₀, hi₀⟩ : I.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl
    obtain ⟨c, hc⟩ := exists_proper β
    exact hI ⟨c, hc, by simp⟩
  have heq : ∀ c, Proper β c → (∀ i ∈ I.erase i₀, c (p i) ≠ c (q i)) → c (p i₀) = c (q i₀) := by
    intro c hc h
    by_contra hne
    refine hI ⟨c, hc, fun i hi => ?_⟩
    by_cases e : i = i₀
    · exact e ▸ hne
    · exact h i (mem_erase.2 ⟨e, hi⟩)
  obtain ⟨z, hz, hzI⟩ := hmin _ (erase_ssubset hi₀)
  -- the slots without links
  let J := {i // i ∈ I.erase i₀}
  let e₀ : (J ⊕ J) ⊕ Fin 2 → Port β :=
    Sum.elim (Sum.elim (fun i => p i) fun i => q i) ![p i₀, q i₀]
  have he₀ : Function.Injective e₀ := by
    have hp : ∀ i j, p i = p j → i = j := fun i j h => Sum.inl_injective (hpq (a₁ := .inl i) (a₂ := .inl j) h)
    have hq : ∀ i j, q i = q j → i = j := fun i j h => Sum.inr_injective (hpq (a₁ := .inr i) (a₂ := .inr j) h)
    have hpq' : ∀ i j, p i ≠ q j := fun i j h => by cases hpq (a₁ := .inl i) (a₂ := .inr j) h
    have hJ : ∀ i : J, (i : ι) ≠ i₀ := fun i => (mem_erase.1 i.2).1
    rintro ((i | i) | k) ((j | j) | k') h
    · exact congrArg _ (congrArg _ (Subtype.ext (hp _ _ h)))
    · exact absurd h (hpq' _ _)
    · fin_cases k'
      · exact absurd (hp _ _ h) (hJ i)
      · exact absurd h (hpq' _ _)
    · exact absurd h.symm (hpq' _ _)
    · exact congrArg _ (congrArg _ (Subtype.ext (hq _ _ h)))
    · fin_cases k'
      · exact absurd h.symm (hpq' _ _)
      · exact absurd (hq _ _ h) (hJ i)
    · fin_cases k
      · exact absurd (hp _ _ h.symm) (hJ j)
      · exact absurd h.symm (hpq' _ _)
    · fin_cases k
      · exact absurd h (hpq' _ _)
      · exact absurd (hq _ _ h.symm) (hJ j)
    · fin_cases k <;> fin_cases k'
      · rfl
      · exact absurd h (hpq' _ _)
      · exact absurd h.symm (hpq' _ _)
      · rfl
  let D : Finset (Port β) := univ \ univ.image e₀
  let D₁ := D.filter fun s => z s = z (p i₀)
  let D₂ := D.filter fun s => z s ≠ z (p i₀)
  have hD : #D₂ = #D₁ + 2 := by
    have h1 := hz.sum_sgn
    rw [← sum_sdiff (subset_univ (univ.image e₀)), sum_image he₀.injOn] at h1
    simp only [Fintype.sum_sum_type, e₀, Sum.elim_inl, Sum.elim_inr] at h1
    rw [← sum_add_distrib, sum_eq_zero fun (i : J) _ => sgn_add_of_ne _ _ (hzI i i.2), Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [← heq z hz hzI] at h1
    have h2 : ∑ s ∈ D, sgn (z s) = sgn (z (p i₀)) * (#D₁ - #D₂) := by
      rw [card_filter, card_filter]
      push_cast
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      generalize z s = x; generalize z (p i₀) = y; revert x y; decide
    change ∑ s ∈ D, _ + _ = _ at h1
    rw [h2] at h1
    have h3 : sgn (z (p i₀)) = 1 ∨ sgn (z (p i₀)) = -1 := by generalize z (p i₀) = y; revert y; decide
    rcases h3 with h3 | h3 <;> rw [h3] at h1 <;> omega
  -- link the slots of `D₁` to slots of `D₂`
  obtain ⟨D₃, hD₃, hcard⟩ := exists_subset_card_eq (show #D₁ ≤ #D₂ by omega)
  have hrest : #(D₂ \ D₃) = 2 := by rw [card_sdiff_of_subset hD₃]; omega
  obtain ⟨d, d', hdd, hd⟩ := card_eq_two.1 hrest
  let g : {s // s ∈ D₁} ≃ {s // s ∈ D₃} := Finset.equivOfCardEq hcard.symm
  have hg : ∀ s, (g s : Port β) ∈ D₂ := fun s => hD₃ (g s).2
  have hdm : ∀ s, s = d ∨ s = d' ↔ s ∈ D₂ ∧ s ∉ D₃ := fun s => by
    have := Finset.ext_iff.1 hd s
    rw [mem_sdiff, mem_insert, mem_singleton] at this; exact this.symm
  let p' : J ⊕ {s // s ∈ D₁} → Port β := Sum.elim (fun i => p i) fun s => s
  let q' : J ⊕ {s // s ∈ D₁} → Port β := Sum.elim (fun i => q i) fun s => g s
  let P : Fin 4 → Port β := ![p i₀, q i₀, d, d']
  have hD12 : ∀ s, s ∈ D₁ → s ∉ D₂ := fun s h h' => (mem_filter.1 h').2 (mem_filter.1 h).2
  have hsurj : Function.Surjective (Sum.elim (Sum.elim p' q') P) := by
    intro s
    by_cases h1 : s ∈ univ.image e₀
    · obtain ⟨(i | i) | k, -, rfl⟩ := mem_image.1 h1
      · exact ⟨.inl (.inl (.inl i)), rfl⟩
      · exact ⟨.inl (.inr (.inl i)), rfl⟩
      · fin_cases k
        · exact ⟨.inr 0, rfl⟩
        · exact ⟨.inr 1, rfl⟩
    · have h2 : s ∈ D := mem_sdiff.2 ⟨mem_univ s, h1⟩
      by_cases h3 : z s = z (p i₀)
      · exact ⟨.inl (.inl (.inr ⟨s, mem_filter.2 ⟨h2, h3⟩⟩)), rfl⟩
      · have h4 : s ∈ D₂ := mem_filter.2 ⟨h2, h3⟩
        by_cases h5 : s ∈ D₃
        · refine ⟨.inl (.inr (.inr (g.symm ⟨s, h5⟩))), ?_⟩
          simp only [q', Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
        · rcases (hdm s).2 ⟨h4, h5⟩ with rfl | rfl
          · exact ⟨.inr 2, rfl⟩
          · exact ⟨.inr 3, rfl⟩
  have hbij : Function.Bijective (Sum.elim (Sum.elim p' q') P) := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, ?_⟩
    have h1 : #D + #(univ.image e₀) = Fintype.card (Port β) := card_sdiff_add_card_eq_card (subset_univ _)
    rw [card_image_of_injective _ he₀, card_univ, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h1
    have h2 : #D₁ + #D₂ = #D := card_filter_add_card_filter_not _
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h1 ⊢
    have h3 : Fintype.card J = #(I.erase i₀) := Fintype.card_coe _
    omega
  refine ⟨⟨W, J ⊕ {s // s ∈ D₁}, β, p', q', P, hbij.1, ⟨z, hz, ?_⟩, fun c hc => ?_⟩⟩
  · rintro (i | s)
    · exact hzI i i.2
    · change z s ≠ z (g s)
      rw [(mem_filter.1 s.2).2]; exact (mem_filter.1 (hg s)).2.symm
  · have h1 : c (P 0) = c (P 1) := heq c hc.1 fun i hi => hc.2 (.inl ⟨i, hi⟩)
    obtain ⟨h2, h3⟩ := hc.four hbij h1
    exact ⟨h1, h2, h3⟩

/-- A broadcaster has solutions with both values at the first free slot. -/
theorem Broadcaster.exists_solution (G : Broadcaster M) (b : Bool) :
    ∃ c, Solves G.β G.p G.q c ∧ (c (G.P 0) = 0 ↔ b = true) := by
  obtain ⟨c, hc⟩ := G.solvable
  by_cases h : c (G.P 0) = 0 ↔ b = true
  · exact ⟨c, hc, h⟩
  · refine ⟨_, hc.flip, ?_⟩
    revert h; generalize c (G.P 0) = x; revert x b; decide

/-! ### The reduction -/

/-- Some pair of bases expresses "not all equal". -/
theorem exists_clause_pair [Finite T] (h : ¬ KonigN (indepSys M) 2) : ∃ (b : Pair M) (κ : T → Option (Fin 4 × Bool)),
    IsClause (symmDiff b.1.1 b.1.2) (splits M b.1.1 b.1.2) κ := by
  have h1 : ¬ Reducible M := fun h1 => h ((sbro_iff_reducible.2 h1).konig 2)
  unfold Reducible at h1
  push Not at h1
  obtain ⟨B, B', hB, hB', h2⟩ := h1
  obtain ⟨σ, hσ⟩ | ⟨κ, hκ⟩ := (isSplitFamily_splits hB hB').exists_clause
  · exact absurd hσ (h2 σ)
  · exact ⟨⟨(B, B'), hB, hB'⟩, κ, hκ⟩

section reduction
variable {V C : Type} [Finite V] [Finite C] (G : Broadcaster M) (b : Pair M) (N : ℕ)

/-- The nodes: `N` copies of the broadcaster for every variable, and one node for every clause. Every clause has an
auxiliary variable. -/
abbrev RedNode (V C : Type) (G : Broadcaster M) (N : ℕ) : Type := ((V ⊕ C) × Fin N × G.W) ⊕ C

/-- The pairs of bases at the nodes. -/
def redPair : RedNode V C G N → Pair M := Sum.elim (fun w => G.β w.2.2) fun _ => b

variable {G b N}

/-- A slot of a copy of the broadcaster. -/
def copySlot (v : V ⊕ C) (k : Fin N) (s : Port G.β) : Port (redPair (V := V) (C := C) G b N) := ⟨.inl (v, k, s.1), s.2⟩

/-- A slot of a clause. -/
def clauseSlot (c : C) (s : Slot b.1.1 b.1.2) : Port (redPair (V := V) (C := C) G b N) := ⟨.inr c, s⟩

/-- The solution given by the values of the variables and the valid splits at the clauses. -/
def redColour (Z : Bool → Port G.β → Fin 2) (F : V ⊕ C → Bool) (Y : C → Finset T) :
    Port (redPair (V := V) (C := C) G b N) → Fin 2
  | ⟨.inl w, s⟩ => Z (F w.1) ⟨w.2.2, s⟩
  | ⟨.inr c, s⟩ => slotColour (B := b.1.1) (B' := b.1.2) (Y c) s

theorem redColour_proper {Z : Bool → Port G.β → Fin 2} (hZ : ∀ b, Proper G.β (Z b)) (F : V ⊕ C → Bool)
    {Y : C → Finset T} (hY : ∀ c, Y c ∈ splits M b.1.1 b.1.2) :
    Proper (redPair (V := V) (C := C) G b N) (redColour Z F Y) := by
  rw [proper_iff]
  rintro (⟨v, k, w⟩ | c)
  · exact proper_iff.1 (hZ (F v)) w
  · exact allowed_of_split' (hY c) _ fun s => rfl

theorem copy_proper {c : Port (redPair (V := V) (C := C) G b N) → Fin 2} (hc : Proper _ c) (v : V ⊕ C) (k : Fin N) :
    Proper G.β fun s => c (copySlot v k s) := by
  rw [proper_iff] at hc ⊢
  exact fun w => hc (.inl (v, k, w))

theorem clause_allowed {c : Port (redPair (V := V) (C := C) G b N) → Fin 2} (hc : Proper _ c) (d : C) :
    Allowed (indepSys M) (fun _ : Slot b.1.1 b.1.2 => ()) slotType fun s => c (clauseSlot d s) := by
  rw [proper_iff] at hc
  exact hc (.inr d)

theorem card_redPort [Finite T] : Nat.card (Port (redPair (V := V) (C := C) G b N)) =
    (Nat.card V + Nat.card C) * (N * Nat.card (Port G.β)) + Nat.card C * Nat.card (Slot b.1.1 b.1.2) := by
  let e : Port (redPair (V := V) (C := C) G b N) ≃ ((V ⊕ C) × Fin N × Port G.β) ⊕ (C × Slot b.1.1 b.1.2) :=
    { toFun := fun s => match s with
        | ⟨.inl w, s⟩ => .inl (w.1, w.2.1, ⟨w.2.2, s⟩)
        | ⟨.inr c, s⟩ => .inr (c, s)
      invFun := fun s => match s with
        | .inl (v, k, s) => copySlot v k s
        | .inr (c, s) => clauseSlot c s
      left_inv := by rintro ⟨⟨v, k, w⟩ | c, s⟩ <;> rfl
      right_inv := by rintro (⟨v, k, s⟩ | ⟨c, s⟩) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_sum, Nat.card_fin]

/-- Places of slots: a copy of the broadcaster and the role of the slot in it, or a slot of a clause. -/
def place : ((V ⊕ C) × Fin N × ((G.ι ⊕ G.ι) ⊕ Fin 4)) ⊕ (C × Slot b.1.1 b.1.2) → Port (redPair (V := V) (C := C) G b N) :=
  Sum.elim (fun a => copySlot a.1 a.2.1 (Sum.elim (Sum.elim G.p G.q) G.P a.2.2)) fun a => clauseSlot a.1 a.2

omit [Finite V] [Finite C] in
theorem place_injective : Function.Injective (place (V := V) (C := C) (G := G) (b := b) (N := N)) := by
  rintro (⟨v, k, r⟩ | ⟨c, s⟩) (⟨v', k', r'⟩ | ⟨c', s'⟩) h
  · have h1 : (Sum.inl (v, k, _) : RedNode V C G N) = .inl (v', k', _) := congrArg Sigma.fst h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl, h2⟩ := h1
    have h3 : Sum.elim (Sum.elim G.p G.q) G.P r = Sum.elim (Sum.elim G.p G.q) G.P r' :=
      Sigma.ext h2 (Sigma.mk.inj h).2
    rw [G.injective h3]
  · cases congrArg Sigma.fst h
  · cases congrArg Sigma.fst h
  · have h1 : (Sum.inr c : RedNode V C G N) = .inr c' := congrArg Sigma.fst h
    obtain rfl := Sum.inr_injective h1
    have h2 : s = s' := eq_of_heq (Sigma.mk.inj h).2
    rw [h2]

end reduction

/-- **The reduction.** If `M` violates property `K_2`, the question whether the points of a 3-uniform hypergraph can be
coloured with two colours without a constant triple reduces to the solvability of systems. -/
theorem system_reduction [Finite T] (h : ¬ KonigN (indepSys M) 2) : ∃ K : ℕ, ∀ (V C : Type) [Finite V] [Finite C]
    (x y z : C → V), ∃ (W ι : Type) (_ : Finite W) (_ : Finite ι) (β : W → Pair M) (p q : ι → Port β),
      Function.Injective (Sum.elim p q) ∧ Nat.card (Port β) ≤ (Nat.card V + Nat.card C) * Nat.card C * K ∧
        ((∃ c, Solves β p q c) ↔ ∃ f : V → Fin 2, ∀ c, ¬ (f (x c) = f (y c) ∧ f (y c) = f (z c))) := by
  classical
  obtain ⟨G⟩ := exists_broadcaster h
  obtain ⟨b, κ, hκ⟩ := exists_clause_pair h
  let S := {t // t ∈ symmDiff b.1.1 b.1.2}
  refine ⟨Nat.card S * Nat.card (Port G.β) + Nat.card (Slot b.1.1 b.1.2), fun V C _ _ x y z => ?_⟩
  have := Fintype.ofFinite C
  let N := Fintype.card (C × S)
  let e : C × S ≃ Fin N := Fintype.equivFin _
  let var : C → Fin 4 → V ⊕ C := fun c => ![.inl (x c), .inl (y c), .inl (z c), .inr c]
  let O := {o : C × S // (κ o.2).isSome}
  let lit : O → Fin 4 × Bool := fun o => (κ o.1.2).get o.2
  have hlit : ∀ o : O, κ o.1.2 = some ((lit o).1, (lit o).2) := fun o => (Option.some_get o.2).symm
  let L := ((V ⊕ C) × Fin N × G.ι) ⊕ ((V ⊕ C) × {k : Fin N // (k : ℕ) + 1 < N}) ⊕ O
  let kp : L → ((V ⊕ C) × Fin N × ((G.ι ⊕ G.ι) ⊕ Fin 4)) ⊕ (C × Slot b.1.1 b.1.2) :=
    Sum.elim (fun a => .inl (a.1, a.2.1, .inl (.inl a.2.2)))
      (Sum.elim (fun a => .inl (a.1, a.2, .inr 1)) fun o => .inr (o.1.1, .inl o.1.2))
  let kq : L → ((V ⊕ C) × Fin N × ((G.ι ⊕ G.ι) ⊕ Fin 4)) ⊕ (C × Slot b.1.1 b.1.2) :=
    Sum.elim (fun a => .inl (a.1, a.2.1, .inl (.inr a.2.2)))
      (Sum.elim (fun a => .inl (a.1, ⟨a.2.1 + 1, a.2.2⟩, .inr 2))
        fun o => .inl (var o.1.1 (lit o).1, e o.1, .inr (if (lit o).2 then 3 else 0)))
  have hk : Function.Injective (Sum.elim kp kq) := by
    have h30 : ∀ o : O, (if (lit o).2 then (3 : Fin 4) else 0) ≠ 1 ∧ (if (lit o).2 then (3 : Fin 4) else 0) ≠ 2 := by
      intro o; cases (lit o).2 <;> decide
    rintro ((⟨v, k, i⟩ | ⟨v, k⟩ | o) | (⟨v, k, i⟩ | ⟨v, k⟩ | o)) ((⟨v', k', i'⟩ | ⟨v', k'⟩ | o') | (⟨v', k', i'⟩ | ⟨v', k'⟩ | o')) h
    all_goals simp only [kp, kq, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      and_false] at h
    · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · obtain ⟨rfl, h2, -⟩ := h; rw [Subtype.ext h2]
    · exact absurd h.2.2 (by decide)
    · exact absurd h.2.2.symm (h30 o').1
    · rw [Subtype.ext (Prod.ext h.1 h.2)]
    · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    · exact absurd h.2.2 (by decide)
    · obtain ⟨rfl, h2, -⟩ := h
      have : (k : Fin N) = k' := Fin.ext (by have := congrArg Fin.val h2; simpa using this)
      rw [Subtype.ext this]
    · exact absurd h.2.2.symm (h30 o').2
    · exact absurd h.2.2 (h30 o).1
    · exact absurd h.2.2 (h30 o).2
    · rw [Subtype.ext (e.injective h.2.1)]
  let p : L → Port (redPair (V := V) (C := C) G b N) := fun l => place (kp l)
  let q : L → Port (redPair (V := V) (C := C) G b N) := fun l => place (kq l)
  refine ⟨RedNode V C G N, L, inferInstance, inferInstance, redPair G b N, p, q, ?_, ?_, ?_, ?_⟩
  · have : Sum.elim p q = place ∘ Sum.elim kp kq := by
      ext l : 1; rcases l with l | l <;> rfl
    rw [this]; exact place_injective.comp hk
  · rw [card_redPort]
    have h1 : N = Nat.card C * Nat.card S := by
      change Fintype.card (C × S) = _
      rw [← Nat.card_eq_fintype_card, Nat.card_prod]
    rw [h1]
    generalize Nat.card V = v; generalize Nat.card C = m; generalize Nat.card S = s
    generalize Nat.card (Port G.β) = g; generalize Nat.card (Slot b.1.1 b.1.2) = t
    have h2 : m * t ≤ (v + m) * m * t := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    calc _ = (v + m) * m * (s * g) + m * t := by ring
      _ ≤ (v + m) * m * (s * g) + (v + m) * m * t := by omega
      _ = _ := by ring
  · rintro ⟨c, hc, hl⟩
    have hcopy : ∀ v k, Solves G.β G.p G.q fun s => c (copySlot v k s) := fun v k =>
      ⟨copy_proper hc v k, fun i => hl (.inl (v, k, i))⟩
    let col : V ⊕ C → Fin N → Fin 2 := fun v k => c (copySlot v k (G.P 0))
    have hstep : ∀ v (n : ℕ) (hn : n + 1 < N), col v ⟨n, by omega⟩ = col v ⟨n + 1, hn⟩ := by
      intro v n hn
      have h1 : c (copySlot v ⟨n, by omega⟩ (G.P 1)) ≠ c (copySlot v ⟨n + 1, hn⟩ (G.P 2)) := hl (.inr (.inl (v, ⟨⟨n, by omega⟩, hn⟩)))
      obtain ⟨h2, -, -⟩ := G.rigid _ (hcopy v ⟨n, by omega⟩)
      obtain ⟨-, -, h3⟩ := G.rigid _ (hcopy v ⟨n + 1, hn⟩)
      rw [← h2] at h1
      revert h1 h3
      change col v _ ≠ _ → col v _ ≠ _ → _
      generalize col v _ = a₁; generalize col v _ = a₂; generalize c _ = a₃
      revert a₁ a₂ a₃; decide
    have hcol : ∀ v (k k' : Fin N), col v k = col v k' := by
      have : ∀ v (n : ℕ) (hn : n < N), col v ⟨n, hn⟩ = col v ⟨0, by omega⟩ := by
        intro v n
        induction n with
        | zero => intro hn; rfl
        | succ n ih => intro hn; rw [← hstep v n hn]; exact ih (by omega)
      intro v k k'; rw [this v k k.2, this v k' k'.2]
    let F : V ⊕ C → Bool := fun v => decide (∃ k, col v k = 0)
    have hF : ∀ v k, F v = decide (col v k = 0) := fun v k => by
      simp only [F]; congr 1; exact propext ⟨fun ⟨k', h⟩ => hcol v k k' ▸ h, fun h => ⟨k, h⟩⟩
    refine ⟨fun v => if F (.inl v) then 0 else 1, fun d hd => ?_⟩
    refine (hκ fun i => F (var d (Fin.castSucc i))).1 ⟨F (.inr d), _, split_of_allowed b.2.1 b.2.2 (clause_allowed hc d),
      fun t ht j σ hj => ?_⟩ ?_
    · have h1 : lits (fun i => F (var d (Fin.castSucc i))) (F (.inr d)) j = F (var d j) := by fin_cases j <;> rfl
      rw [h1, mem_filter]
      let o : O := ⟨(d, ⟨t, ht⟩), by simp [hj]⟩
      have h2 : lit o = (j, σ) := Option.some_injective _ ((hlit o).symm.trans hj)
      have h3 : c (clauseSlot d (.inl ⟨t, ht⟩)) ≠ c (copySlot (var d (lit o).1) (e o.1) (G.P (if (lit o).2 then 3 else 0))) :=
        hl (.inr (.inr o))
      rw [h2] at h3
      rw [hF _ (e o.1)]
      obtain ⟨-, h5, h6⟩ := G.rigid _ (hcopy (var d j) (e o.1))
      have h7 : (t ∈ symmDiff b.1.1 b.1.2 ∧ ∃ h, c (clauseSlot d (.inl ⟨t, h⟩)) = 0) ↔ c (clauseSlot d (.inl ⟨t, ht⟩)) = 0 :=
        ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ht, ht, h⟩⟩
      refine h7.trans ?_
      cases σ
      · have h3 : c (clauseSlot d (.inl ⟨t, ht⟩)) ≠ col (var d j) (e o.1) := h3
        revert h3; generalize c _ = a₁; generalize col _ _ = a₂; revert a₁ a₂; decide
      · have h3 : c (clauseSlot d (.inl ⟨t, ht⟩)) ≠ c (copySlot (var d j) (e o.1) (G.P 3)) := h3
        rw [← h5] at h3
        change col (var d j) (e o.1) ≠ _ at h6
        revert h3 h6; generalize c _ = a₁; generalize col _ _ = a₂; generalize c _ = a₃; revert a₁ a₂ a₃; decide
    · have h8 : ∀ a a' : Bool, (if a then (0 : Fin 2) else 1) = (if a' then 0 else 1) → a = a' := by decide
      exact ⟨h8 _ _ hd.1, h8 _ _ hd.2⟩
  · rintro ⟨f, hf⟩
    have dec : ∀ a₁ a₂ a₃ : Fin 2, ¬ (a₁ = a₂ ∧ a₂ = a₃) →
        ¬ (decide (a₁ = 0) = decide (a₂ = 0) ∧ decide (a₂ = 0) = decide (a₃ = 0)) := by decide
    choose g Y hY hYκ using fun d => (hκ ![decide (f (x d) = 0), decide (f (y d) = 0), decide (f (z d) = 0)]).2
      (dec _ _ _ (hf d))
    choose Z hZ hZ0 using G.exists_solution
    let F : V ⊕ C → Bool := Sum.elim (fun v => decide (f v = 0)) g
    refine ⟨redColour Z F Y, redColour_proper (fun b => (hZ b).1) F hY, ?_⟩
    rintro (⟨v, k, i⟩ | ⟨v, k⟩ | o)
    · exact (hZ (F v)).2 i
    · obtain ⟨h1, -, h3⟩ := G.rigid _ (hZ (F v))
      change Z (F v) (G.P 1) ≠ Z (F v) (G.P 2)
      rw [← h1]; exact h3
    · have h1 := hYκ o.1.1 o.1.2 o.1.2.2 _ _ (hlit o)
      have h2 : ∀ j, lits ![decide (f (x o.1.1) = 0), decide (f (y o.1.1) = 0), decide (f (z o.1.1) = 0)] (g o.1.1) j =
          F (var o.1.1 j) := by intro j; fin_cases j <;> rfl
      rw [h2] at h1
      change (if (o.1.2 : T) ∈ Y o.1.1 then (0 : Fin 2) else 1) ≠
        Z (F (var o.1.1 (lit o).1)) (G.P (if (lit o).2 then 3 else 0))
      generalize (lit o).2 = σ at h1 ⊢
      generalize F (var o.1.1 (lit o).1) = b' at h1 ⊢
      obtain ⟨-, h4, h5⟩ := G.rigid _ (hZ b')
      have h6 := hZ0 b'
      by_cases h7 : (o.1.2 : T) ∈ Y o.1.1
      · rw [ite_eq_left h7]
        have h1 := h1.1 h7
        subst h1
        cases b'
        · change 0 ≠ Z false (G.P 0)
          intro h8; have := h6.1 h8.symm; cases this
        · change 0 ≠ Z true (G.P 3)
          rw [← h4, ← h6.2 rfl]; exact h5
      · rw [ite_eq_right h7]
        have h1 : b' ≠ σ := fun h => h7 (h1.2 h)
        cases b' <;> cases σ
        · exact absurd rfl h1
        · change 1 ≠ Z false (G.P 3)
          rw [← h4]
          have h8 : Z false (G.P 0) ≠ 0 := fun h => by cases h6.1 h
          revert h5 h8; generalize Z false _ = a₁; generalize Z false _ = a₂; revert a₁ a₂; decide
        · change 1 ≠ Z true (G.P 0)
          rw [h6.2 rfl]; decide
        · exact absurd rfl h1

end Trailcore
