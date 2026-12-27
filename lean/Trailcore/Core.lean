import Trailcore.Rerouting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Trail cores, identically self-dual matroids and pairings

* `IsTrailCore`: conditions (H) and (S) of Definition 4.1.
* `IsTrailCore.isRerouting`: Proposition 13.2(a).
* `isTrailCore_of_selfDual`: Lemma 4.3.
* `isRerouting_of_pairing`: a family that contains all transversals of a pairing.
* `IsRerouting.union`: Proposition 13.2(b).
-/

namespace Trailcore

variable {P : Type*} [DecidableEq P]

/-- A general criterion for extendability: a property of words that implies tameness and can always be
continued. -/
theorem extendable_of_strategy {S : Finset P} {C : Set (Finset P)} {X : Finset P}
    (G : Word P → Prop) (hT : ∀ s, G s → Tame C X s)
    (hnd : ∀ s, G s → (s.map Prod.fst).Nodup ∧ ∀ p ∈ s.map Prod.fst, p ∈ X)
    (hstep : ∀ s, G s → ∀ p ∈ X, p ∉ s.map Prod.fst →
      ∃ q ∈ S \ X, q ∉ s.map Prod.snd ∧ G (s ++ [(p, q)])) :
    ∀ s, G s → Extendable S C X s := by
  suffices H : ∀ n s, G s → X.card - s.length = n → Extendable S C X s from
    fun s hs => H _ s hs rfl
  intro n
  induction n with
  | zero =>
    intro s hs hn
    obtain ⟨h1, h2⟩ := hnd s hs
    refine .mk s (hT s hs) id ?_ ?_ <;>
    · intro p hp hps
      exfalso
      have hsub : insert p (s.map Prod.fst).toFinset ⊆ X := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hp
        · exact h2 x (List.mem_toFinset.1 hx)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa using hps), List.toFinset_card_of_nodup h1,
        List.length_map] at this
      omega
  | succ n ih =>
    intro s hs hn
    classical
    choose! f hf using hstep s hs
    refine .mk s (hT s hs) f (fun p hp hps => ⟨(hf p hp hps).1, (hf p hp hps).2.1⟩) ?_
    intro p hp hps
    exact ih _ (hf p hp hps).2.2 (by simp; omega)

/-- `p → q` at `X`: exchanging `p` for `q` stays in the family. -/
def Arrow (C : Set (Finset P)) (X : Finset P) (p q : P) : Prop := insert q (X.erase p) ∈ C

/-- Trail cores (Definition 4.1). -/
structure IsTrailCore (S : Finset P) (C : Set (Finset P)) : Prop where
  nonempty : C.Nonempty
  subset : ∀ X ∈ C, X ⊆ S
  compl : ∀ X ∈ C, S \ X ∈ C
  /-- Condition (H). -/
  hall : ∀ X ∈ C, ∀ I ⊆ X, ∃ Q ⊆ S \ X, I.card ≤ Q.card ∧ ∀ q ∈ Q, ∃ p ∈ I, Arrow C X p q
  /-- Condition (S). -/
  seq : ∀ X ∈ C, ∀ s : Word P, (s.map Prod.fst).Nodup → (s.map Prod.snd).Nodup →
    (∀ x ∈ s, x.1 ∈ X ∧ x.2 ∈ S \ X ∧ Arrow C X x.1 x.2) →
    s.Pairwise (fun x y => ¬ Arrow C X x.1 y.2) → exch X s ∈ C

theorem exists_of_not_pairwise {α : Type*} {R : α → α → Prop} :
    ∀ {s : List α}, ¬ s.Pairwise R → ∃ u x v y t, s = u ++ x :: (v ++ y :: t) ∧ ¬ R x y := by
  intro s
  induction s with
  | nil => simp
  | cons a s ih =>
    intro h
    rw [List.pairwise_cons, not_and_or] at h
    rcases h with h | h
    · push Not at h
      obtain ⟨y, hy, hn⟩ := h
      obtain ⟨v, t, rfl⟩ := List.append_of_mem hy
      exact ⟨[], a, v, y, t, rfl, hn⟩
    · obtain ⟨u, x, v, y, t, rfl, hn⟩ := ih h
      exact ⟨a :: u, x, v, y, t, rfl, hn⟩

/-- In a trail core every word along arrows is tame. -/
theorem IsTrailCore.tame {S : Finset P} {C : Set (Finset P)} (hC : IsTrailCore S C) {X : Finset P}
    (hX : X ∈ C) : ∀ s : Word P, (s.map Prod.fst).Nodup → (s.map Prod.snd).Nodup →
    (∀ x ∈ s, x.1 ∈ X ∧ x.2 ∈ S \ X ∧ Arrow C X x.1 x.2) → Tame C X s := by
  suffices H : ∀ n, ∀ s : Word P, s.length = n → (s.map Prod.fst).Nodup → (s.map Prod.snd).Nodup →
      (∀ x ∈ s, x.1 ∈ X ∧ x.2 ∈ S \ X ∧ Arrow C X x.1 x.2) → Tame C X s from
    fun s => H _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn h1 h2 h3
    have hdel : ∀ u x v, s = u ++ x :: v → Tame C X (u ++ v) := by
      rintro u x v rfl
      have hsub : List.Sublist (u ++ v) (u ++ x :: v) := (List.sublist_cons_self x v).append_left u
      refine ih (u ++ v).length (by simp at hn ⊢; omega) _ rfl (h1.sublist (hsub.map _))
        (h2.sublist (hsub.map _)) (fun y hy => h3 y (hsub.subset hy))
    by_cases hp : s.Pairwise (fun x y => ¬ Arrow C X x.1 y.2)
    · exact .good s hdel (hC.seq X hX s h1 h2 h3 hp)
    · obtain ⟨u, ⟨p, q⟩, v, ⟨p', q'⟩, t, rfl, hn'⟩ := exists_of_not_pairwise hp
      refine .short _ (u ++ (p, q') :: t) hdel (.single ⟨u, v, t, p, q, p', q'⟩) ?_
      refine ih (u ++ (p, q') :: t).length (by simp at hn ⊢; omega) _ rfl ?_ ?_ ?_
      · refine h1.sublist ?_
        simp only [List.map_append, List.map_cons]
        exact (((List.sublist_cons_self p' _).trans
          (List.sublist_append_right (v.map Prod.fst) _)).cons_cons p).append_left _
      · refine h2.sublist ?_
        simp only [List.map_append, List.map_cons]
        exact ((List.sublist_append_right (v.map Prod.snd) _).cons q).append_left _
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact h3 x (by simp [hx])
        · exact ⟨(h3 (p, q) (by simp)).1, (h3 (p', q') (by simp)).2.1, not_not.1 hn'⟩
        · exact h3 x (by simp [hx])

/-- **Proposition 13.2(a)**: every trail core is a rerouting system. -/
theorem IsTrailCore.isRerouting {S : Finset P} {C : Set (Finset P)} (hC : IsTrailCore S C) :
    IsRerouting S C := by
  classical
  refine ⟨hC.nonempty, hC.subset, hC.compl, fun X hX => ?_⟩
  -- Hall's theorem gives a system of distinct exits
  obtain ⟨φ, hinj, hφ⟩ : ∃ φ : X → P, Function.Injective φ ∧
      ∀ p : X, φ p ∈ (S \ X).filter (fun q => Arrow C X p q) := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective]
    intro I
    obtain ⟨Q, hQ, hcard, hQ'⟩ := hC.hall X hX (I.map (Function.Embedding.subtype _))
      (fun x hx => by simp at hx; exact hx.1)
    rw [Finset.card_map] at hcard
    refine hcard.trans (Finset.card_le_card fun q hq => ?_)
    obtain ⟨p, hp, ha⟩ := hQ' q hq
    simp only [Finset.mem_map, Function.Embedding.subtype_apply] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hQ hq, ha⟩⟩
  let G : Word P → Prop := fun s => (s.map Prod.fst).Nodup ∧ ∀ x ∈ s, ∃ h : x.1 ∈ X, x.2 = φ ⟨x.1, h⟩
  have hsnd : ∀ s, G s → (s.map Prod.snd).Nodup := by
    intro s hs
    have : ∀ s : Word P, (s.map Prod.fst).Nodup → (∀ x ∈ s, ∃ h : x.1 ∈ X, x.2 = φ ⟨x.1, h⟩) →
        (s.map Prod.snd).Nodup := by
      intro s
      induction s with
      | nil => simp
      | cons x s ih =>
        intro h1 h2
        rw [List.map_cons, List.nodup_cons] at h1 ⊢
        refine ⟨fun hm => h1.1 ?_, ih h1.2 fun y hy => h2 y (by simp [hy])⟩
        obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hm
        obtain ⟨hx1, hx2⟩ := h2 x (by simp)
        obtain ⟨hy1, hy2⟩ := h2 y (by simp [hy])
        rw [hx2, hy2] at hxy
        have := congrArg Subtype.val (hinj hxy)
        exact List.mem_map.2 ⟨y, hy, this⟩
    exact this s hs.1 hs.2
  refine extendable_of_strategy G ?_ ?_ ?_ [] ⟨by simp, by simp⟩
  · intro s hs
    refine hC.tame hX s hs.1 (hsnd s hs) fun x hx => ?_
    obtain ⟨h1, h2⟩ := hs.2 x hx
    have := Finset.mem_filter.1 (hφ ⟨x.1, h1⟩)
    rw [← h2] at this
    exact ⟨h1, this⟩
  · intro s hs
    refine ⟨hs.1, fun p hp => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact (hs.2 x hx).1
  · intro s hs p hp hps
    have hG : G (s ++ [(p, φ ⟨p, hp⟩)]) := by
      constructor
      · rw [List.map_append, List.nodup_append]
        refine ⟨hs.1, by simp, ?_⟩
        intro a ha b hb e
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb; subst e; exact hps ha
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hs.2 x hx
        · exact ⟨hp, rfl⟩
    refine ⟨_, (Finset.mem_filter.1 (hφ ⟨p, hp⟩)).1, ?_, hG⟩
    have := hsnd _ hG
    rw [List.map_append, List.nodup_append] at this
    intro hm
    exact this.2.2 _ hm _ (by simp) rfl

/-! ### Identically self-dual matroids -/

/-- **Lemma 4.3**: the bases of an identically self-dual matroid form a trail core. -/
theorem isTrailCore_of_selfDual (N : Matroid P) (S : Finset P) (hS : N.E = S)
    (hsd : ∀ B, N.IsBase B → N.IsBase (N.E \ B)) :
    IsTrailCore S {X : Finset P | N.IsBase X} := by
  classical
  have hbS : ∀ X : Finset P, N.IsBase X → X ⊆ S := fun X hX => by
    have := hX.subset_ground; rw [hS] at this; exact_mod_cast this
  have harrow : ∀ X : Finset P, N.IsBase X → ∀ p ∈ X, ∀ q ∈ S \ X,
      (Arrow {X : Finset P | N.IsBase X} X p q ↔ q ∉ N.closure ((X : Set P) \ {p})) := by
    intro X hX p hp q hq
    obtain ⟨hqS, hqX⟩ := Finset.mem_sdiff.1 hq
    have hc : ((insert q (X.erase p) : Finset P) : Set P) = insert q ((X : Set P) \ {p}) := by simp
    constructor
    · intro h
      have h' : N.IsBase (insert q ((X : Set P) \ {p})) := by rw [← hc]; exact h
      have := h'.indep.notMem_closure_sdiff_of_mem (Set.mem_insert q _)
      rwa [Set.insert_sdiff_of_mem _ (Set.mem_singleton q), Set.sdiff_singleton_eq_self] at this
      simp [hqX]
    · intro h
      show N.IsBase _
      rw [hc]
      exact hX.exchange_base_of_notMem_closure hp h (by rw [hS]; exact_mod_cast hqS)
  refine ⟨?_, hbS, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := N.exists_isBase
    have hfin : B.Finite := (Finset.finite_toSet S).subset (hS ▸ hB.subset_ground)
    exact ⟨hfin.toFinset, by simpa using hB⟩
  · intro X hX
    have := hsd _ hX
    rw [hS] at this
    show N.IsBase ((S \ X : Finset P) : Set P)
    rwa [Finset.coe_sdiff]
  · intro X (hX : N.IsBase X) I hI
    refine ⟨(S \ X).filter (fun q => ∃ p ∈ I, Arrow _ X p q), Finset.filter_subset _ _, ?_,
      fun q hq => (Finset.mem_filter.1 hq).2⟩
    set Q := (S \ X).filter (fun q => ∃ p ∈ I, Arrow {X : Finset P | N.IsBase X} X p q) with hQdef
    -- the remaining exits lie in the closure of `X \ I`
    have hY : N.IsBase ((S \ X : Finset P) : Set P) := by
      have := hsd _ hX; rw [hS] at this; rwa [Finset.coe_sdiff]
    have hsub : (((S \ X) \ Q : Finset P) : Set P) ⊆ N.closure ((X \ I : Finset P) : Set P) := by
      intro q hq
      have hq' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hq)
      have hqE : q ∈ N.E := by
        rw [hS]; exact_mod_cast (Finset.mem_sdiff.1 hq'.1).1
      have hno : ∀ p ∈ I, q ∈ N.closure ((X : Set P) \ {p}) := by
        intro p hp
        by_contra hcon
        exact hq'.2 (Finset.mem_filter.2 ⟨hq'.1, p, hp, (harrow X hX p (hI hp) q hq'.1).2 hcon⟩)
      -- closure of an intersection inside an independent set
      by_contra hcon
      have hXI : N.Indep ((X \ I : Finset P) : Set P) :=
        hX.indep.subset (by exact_mod_cast Finset.sdiff_subset)
      -- take the fundamental circuit
      have hqX : q ∉ (X : Set P) := by exact_mod_cast (Finset.mem_sdiff.1 hq'.1).2
      have hqcl : q ∈ N.closure (X : Set P) := by rw [hX.closure_eq]; exact hqE
      have hcirc := hX.indep.fundCircuit_isCircuit hqcl hqX
      have hsubC : N.fundCircuit q X ⊆ insert q ((X \ I : Finset P) : Set P) := by
        intro x hx
        by_cases hxq : x = q
        · exact .inl hxq
        · right
          have hxX : x ∈ (X : Set P) := by
            rcases N.fundCircuit_subset_insert q X hx with h | h
            · exact absurd h hxq
            · exact h
          rw [Finset.coe_sdiff]
          refine ⟨hxX, fun hxI => ?_⟩
          have h1 := hno x (by exact_mod_cast hxI)
          have h2 := (hX.indep.mem_fundCircuit_iff hqcl hqX).1 hx
          have hins : N.Indep (insert q ((X : Set P) \ {x})) := by
            have : insert q (X : Set P) \ {x} = insert q ((X : Set P) \ {x}) := by
              rw [Set.insert_sdiff_singleton_comm (Ne.symm hxq)]
            rwa [this] at h2
          have h3 := hins.notMem_closure_sdiff_of_mem (Set.mem_insert q _)
          rw [Set.insert_sdiff_of_mem _ (Set.mem_singleton q), Set.sdiff_singleton_eq_self] at h3
          · exact h3 h1
          · exact fun h => hqX h.1
      have hins : N.Indep (insert q ((X \ I : Finset P) : Set P)) := by
        rw [hXI.insert_indep_iff]; exact .inl ⟨hqE, hcon⟩
      exact hcirc.dep.not_indep (hins.subset hsubC)
    have hind : N.Indep (((S \ X) \ Q : Finset P) : Set P) :=
      hY.indep.subset (by exact_mod_cast Finset.sdiff_subset)
    have hle : (((S \ X) \ Q : Finset P) : Set P).encard ≤ ((X \ I : Finset P) : Set P).encard := by
      have h1 := hind.encard_le_eRk_of_subset hsub
      rw [N.eRk_closure_eq] at h1
      exact h1.trans (N.eRk_le_encard _)
    have hXY : (X : Set P).encard = ((S \ X : Finset P) : Set P).encard :=
      hX.encard_eq_encard_of_isBase hY
    simp only [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le, Nat.cast_inj] at hle hXY
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_sdiff_of_subset hI] at hle
    have h1 : Q.card ≤ (S \ X).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 := Finset.card_le_card hI
    change I.card ≤ Q.card
    change _ - Q.card ≤ _ at hle
    omega
  · intro X (hX : N.IsBase X) s
    show _ → _ → _ → _ → N.IsBase ((exch X s : Finset P) : Set P)
    induction s with
    | nil => intros; simpa [exch] using hX
    | cons x s ih =>
      obtain ⟨p, q⟩ := x
      intro h1 h2 h3 hp
      rw [List.map_cons, List.nodup_cons] at h1 h2
      rw [List.pairwise_cons] at hp
      have hJ := ih h1.2 h2.2 (fun y hy => h3 y (List.mem_cons_of_mem _ hy)) hp.2
      obtain ⟨hpX, hq, hpq⟩ := h3 (p, q) (by simp)
      have hsndX : ∀ y ∈ s.map Prod.snd, y ∉ X := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact (Finset.mem_sdiff.1 (h3 z (List.mem_cons_of_mem _ hz)).2.1).2
      have hpJ : p ∈ ((exch X s : Finset P) : Set P) := by
        simp only [exch, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
        exact .inl ⟨hpX, h1.1⟩
      -- everything that remains lies in the closure of `X - p`
      have hsub : ((exch X s : Finset P) : Set P) \ {p} ⊆ N.closure ((X : Set P) \ {p}) := by
        rintro y ⟨hy, hyp⟩
        simp only [exch, Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hy
        rcases hy with ⟨hy, _⟩ | hy
        · exact N.mem_closure_of_mem ⟨hy, hyp⟩ (Set.sdiff_subset.trans hX.subset_ground)
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          have hz3 := h3 z (List.mem_cons_of_mem _ hz)
          by_contra hcon
          exact hp.1 z hz ((harrow X hX p hpX z.2 hz3.2.1).2 hcon)
      have hqn : q ∉ N.closure (((exch X s : Finset P) : Set P) \ {p}) := fun h =>
        (harrow X hX p hpX q hq).1 hpq (N.closure_subset_closure_of_subset_closure hsub h)
      have hqE : q ∈ N.E := by rw [hS]; exact_mod_cast (Finset.mem_sdiff.1 hq).1
      have := hJ.exchange_base_of_notMem_closure hpJ hqn hqE
      convert this using 1
      ext y
      simp only [exch, List.map_cons, List.toFinset_cons, Finset.coe_union, Finset.coe_sdiff,
        Finset.coe_insert, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
        List.mem_toFinset, Set.mem_singleton_iff]
      have h4 : ∀ y, y ∈ s.map Prod.snd → y ≠ p := fun y hy e => hsndX y hy (e ▸ hpX)
      have h5 := h4 y
      tauto

/-! ### Families that contain the transversals of a pairing -/

/-- A family closed under complement that contains every transversal of a pairing, given by an
involution `σ` without fixed points on `S`, contains a rerouting system. -/
theorem isRerouting_of_pairing (S : Finset P) (σ : P → P) (hσS : ∀ p ∈ S, σ p ∈ S)
    (hσσ : ∀ p ∈ S, σ (σ p) = p) (hσ : ∀ p ∈ S, σ p ≠ p) :
    IsRerouting S {X : Finset P | X ⊆ S ∧ ∀ p ∈ S, (p ∈ X ↔ σ p ∉ X)} := by
  classical
  have key : ∀ T : Finset P, T ⊆ S → (∀ p ∈ T, σ p ∈ T) →
      ∃ X ⊆ T, ∀ p ∈ T, (p ∈ X ↔ σ p ∉ X) := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hTS hT
      rcases T.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact ⟨∅, by simp, by simp⟩
      · have hps := hTS hp
        obtain ⟨X, hX, h⟩ := ih ((T.erase p).erase (σ p))
          ((Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hp))
          (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hTS) (by
            intro x hx
            simp only [Finset.mem_erase, ne_eq] at hx ⊢
            obtain ⟨h1, h2, h3⟩ := hx
            have hxS := hTS h3
            refine ⟨fun e => h2 ?_, fun e => h1 ?_, hT x h3⟩
            · rw [← hσσ x hxS, e, hσσ p hps]
            · rw [← hσσ x hxS, e])
        have hσX : σ p ∉ X := fun hm => by simpa using hX hm
        have hpX : p ∉ X := fun hm => by simpa using hX hm
        refine ⟨insert p X, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hp
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hX hx))
        · intro x hx
          by_cases h1 : x = p
          · subst h1; simp [hσ x hps, hσX]
          by_cases h2 : x = σ p
          · subst h2; simp [hσσ p hps, hσ p hps, hσX]
          · have h3 : σ x ≠ p := fun e => h2 (by rw [← e, hσσ x (hTS hx)])
            simp only [Finset.mem_insert, h1, h3, false_or]
            exact h x (by simp [h1, h2, hx])
  refine ⟨?_, fun X hX => hX.1, ?_, ?_⟩
  · obtain ⟨X, h1, h2⟩ := key S subset_rfl hσS
    exact ⟨X, h1, h2⟩
  · rintro X ⟨h1, h2⟩
    refine ⟨Finset.sdiff_subset, fun p hp => ?_⟩
    have := h2 p hp
    simp only [Finset.mem_sdiff, hp, hσS p hp, true_and]; tauto
  · rintro X ⟨h1, h2⟩
    let G : Word P → Prop := fun s => (s.map Prod.fst).Nodup ∧ ∀ x ∈ s, x.1 ∈ X ∧ x.2 = σ x.1
    have hmem : ∀ s, G s → ∀ y ∈ S, (y ∈ s.map Prod.snd ↔ σ y ∈ s.map Prod.fst) := by
      intro s hs y hy
      constructor
      · intro hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        obtain ⟨h3, h4⟩ := hs.2 x hx
        rw [h4, hσσ _ (h1 h3)]; exact List.mem_map_of_mem hx
      · intro hm
        obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hm
        obtain ⟨h3, h4⟩ := hs.2 x hx
        refine List.mem_map.2 ⟨x, hx, ?_⟩
        rw [h4, hxy, hσσ y hy]
    have hexch : ∀ s, G s → exch X s ∈ {X : Finset P | X ⊆ S ∧ ∀ p ∈ S, (p ∈ X ↔ σ p ∉ X)} := by
      intro s hs
      constructor
      · intro y hy
        simp only [exch, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset] at hy
        rcases hy with hy | hy
        · exact h1 hy.1
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          rw [(hs.2 x hx).2]; exact hσS _ (h1 (hs.2 x hx).1)
      · intro y hy
        have e1 := hmem s hs y hy
        have e2 := hmem s hs (σ y) (hσS y hy)
        rw [hσσ y hy] at e2
        have e3 := h2 y hy
        have hf : ∀ z, z ∈ s.map Prod.fst → z ∈ X := by
          intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz; exact (hs.2 x hx).1
        have f1 := hf y; have f2 := hf (σ y)
        simp only [exch, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
        tauto
    have hT : ∀ n, ∀ s, s.length = n → G s →
        Tame {X : Finset P | X ⊆ S ∧ ∀ p ∈ S, (p ∈ X ↔ σ p ∉ X)} X s := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro s hn hs
        refine .good s ?_ (hexch s hs)
        rintro u x v rfl
        have hsub : List.Sublist (u ++ v) (u ++ x :: v) := (List.sublist_cons_self x v).append_left u
        exact ih _ (by simp at hn ⊢; omega) _ rfl
          ⟨hs.1.sublist (hsub.map _), fun y hy => hs.2 y (hsub.subset hy)⟩
    refine extendable_of_strategy G (fun s hs => hT _ s rfl hs) ?_ ?_ [] ⟨by simp, by simp⟩
    · intro s hs
      refine ⟨hs.1, fun p hp => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact (hs.2 x hx).1
    · intro s hs p hp hps
      have hpS := h1 hp
      refine ⟨σ p, Finset.mem_sdiff.2 ⟨hσS p hpS, (h2 p hpS).1 hp⟩, ?_, ?_⟩
      · rw [hmem s hs _ (hσS p hpS), hσσ p hpS]; exact hps
      · constructor
        · rw [List.map_append, List.nodup_append]
          refine ⟨hs.1, by simp, ?_⟩
          rintro a ha b hb rfl
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          subst hb; exact hps ha
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hs.2 x hx
          · exact ⟨hp, rfl⟩

/-! ### The largest rerouting system -/

theorem Tame.mono {C D : Set (Finset P)} (h : C ⊆ D) {X : Finset P} {s : Word P} (hs : Tame C X s) :
    Tame D X s := by
  induction hs with
  | good s _ h1 ih => exact .good s ih (h h1)
  | short s s' _ h1 _ ih ih' => exact .short s s' ih h1 ih'

theorem Extendable.mono {S : Finset P} {C D : Set (Finset P)} (h : C ⊆ D) {X : Finset P} {s : Word P}
    (hs : Extendable S C X s) : Extendable S D X s := by
  induction hs with
  | mk s ht f hf _ ih => exact .mk s (ht.mono h) f hf ih

/-- **Proposition 13.2(b)**: unions of rerouting systems are rerouting systems. -/
theorem IsRerouting.sUnion {S : Finset P} {𝒞 : Set (Set (Finset P))} (hne : 𝒞.Nonempty)
    (h : ∀ C ∈ 𝒞, IsRerouting S C) : IsRerouting S (⋃₀ 𝒞) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hne
    obtain ⟨X, hX⟩ := (h C hC).nonempty
    exact ⟨X, C, hC, hX⟩
  · rintro X ⟨C, hC, hX⟩; exact (h C hC).subset X hX
  · rintro X ⟨C, hC, hX⟩; exact ⟨C, hC, (h C hC).compl X hX⟩
  · rintro X ⟨C, hC, hX⟩; exact ((h C hC).ext X hX).mono (Set.subset_sUnion_of_mem hC)

/-- Every family that contains a rerouting system contains a largest one. -/
theorem exists_largest_rerouting {S : Finset P} {R : Set (Finset P)}
    (h : ∃ C ⊆ R, IsRerouting S C) :
    ∃ C ⊆ R, IsRerouting S C ∧ ∀ D ⊆ R, IsRerouting S D → D ⊆ C := by
  refine ⟨⋃₀ {C | C ⊆ R ∧ IsRerouting S C}, ?_, ?_, ?_⟩
  · rintro X ⟨C, hC, hX⟩; exact hC.1 hX
  · obtain ⟨C, h1, h2⟩ := h
    exact IsRerouting.sUnion ⟨C, h1, h2⟩ fun C hC => hC.2
  · intro D h1 h2; exact Set.subset_sUnion_of_mem ⟨h1, h2⟩

end Trailcore
