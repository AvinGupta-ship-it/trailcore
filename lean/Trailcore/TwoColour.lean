import Trailcore.Dichotomy
import Trailcore.Closure

/-!
# Theorem 11: the two-colour problem for a fixed matroid

* `common_circuit_trans`: lying in a common circuit is a transitive relation.
* `exists_connected_restriction`: a matroid without property `K_2` has a connected restriction without it.
* `two_colour_dichotomy`: either `M` has the Kőnig property, and every typed graph whose stars are covered by two
  independent sets is 2-colourable, or 2-colourability of 3-uniform hypergraphs reduces to the 2-colourability of such
  graphs, with graphs of polynomial size.
-/

namespace Trailcore

open scoped Matroid

variable {T : Type}

/-- If two circuits meet, any element of the first and any element of the second lie in a common circuit. -/
theorem common_circuit [Finite T] {M : Matroid T} : ∀ (n : ℕ) (C D : Set T), M.IsCircuit C → M.IsCircuit D →
    (C ∩ D).Nonempty → (C ∪ D).ncard = n → ∀ x ∈ C, ∀ z ∈ D, ∃ F, M.IsCircuit F ∧ x ∈ F ∧ z ∈ F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C D hC hD hne hn x hx z hz
    by_cases hxD : x ∈ D
    · exact ⟨D, hD, hxD, hz⟩
    by_cases hzC : z ∈ C
    · exact ⟨C, hC, hx, hzC⟩
    have hlt : ∀ {F G : Set T}, F ∪ G ⊂ C ∪ D → (F ∪ G).ncard < n := fun h =>
      hn ▸ Set.ncard_lt_ncard h (Set.toFinite _)
    obtain ⟨e, heC, heD⟩ := hne
    obtain ⟨F, hF, hFc, hxF⟩ := hC.strong_elimination hD heC heD hx hxD
    obtain ⟨G, hG, hGc, hzG⟩ := hD.strong_elimination hC heD heC hz hzC
    rw [Set.union_comm] at hG
    have heF : e ∉ F := fun h => (hF h).2 rfl
    have heG : e ∉ G := fun h => (hG h).2 rfl
    have hFs : F ⊆ C ∪ D := hF.trans Set.sdiff_subset
    have hGs : G ⊆ C ∪ D := hG.trans Set.sdiff_subset
    -- `F` meets `D`, since it is not a proper subset of `C`
    have hFD : (F ∩ D).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h1 : F ⊆ C := fun t ht => (hFs ht).resolve_right fun h' => by
        have : t ∈ F ∩ D := ⟨ht, h'⟩
        rw [h] at this; exact this
      exact heF (hFc.eq_of_subset_isCircuit hC h1 ▸ heC)
    -- `G` is not contained in `D`
    obtain ⟨t, htG, htD⟩ : ∃ t ∈ G, t ∉ D := by
      by_contra h
      push Not at h
      exact heG (hGc.eq_of_subset_isCircuit hD h ▸ heD)
    by_cases h1 : F ∪ D = C ∪ D
    · -- then `F` and `G` meet, and their union does not contain `e`
      have htF : t ∈ F := (h1.symm ▸ hGs htG : t ∈ F ∪ D).resolve_right htD
      exact ih _ (hlt ⟨Set.union_subset hFs hGs, fun h => (h (.inl heC)).elim heF heG⟩) F G hFc hGc ⟨t, htF, htG⟩ rfl
        x hxF z hzG
    · refine ih _ (hlt ⟨Set.union_subset hFs Set.subset_union_right, fun h => h1 ?_⟩) F D hFc hD hFD rfl x hxF z hz
      exact Set.Subset.antisymm (Set.union_subset hFs Set.subset_union_right) h

/-- Lying in a common circuit is a transitive relation. -/
theorem common_circuit_trans [Finite T] {M : Matroid T} {x y z : T} (h : ∃ C, M.IsCircuit C ∧ x ∈ C ∧ y ∈ C)
    (h' : ∃ C, M.IsCircuit C ∧ y ∈ C ∧ z ∈ C) : ∃ C, M.IsCircuit C ∧ x ∈ C ∧ z ∈ C := by
  obtain ⟨C, hC, hx, hy⟩ := h
  obtain ⟨D, hD, hy', hz⟩ := h'
  exact common_circuit _ C D hC hD ⟨y, hy, hy'⟩ rfl x hx z hz

/-- Classes of a restriction. -/
theorem cnt_mem_restrict {E : Type*} {M : Matroid T} {X : Set T} {τ : E → T} {A : Finset E} :
    cnt τ A ∈ indepSys (M ↾ X) ↔ cnt τ A ∈ indepSys M ∧ ∀ e ∈ A, τ e ∈ X := by
  rw [cnt_mem_indepSys, cnt_mem_indepSys, Matroid.restrict_indep_iff, and_assoc, Set.image_subset_iff]
  rfl

/-- If every circuit in `X` lies in `Y` or avoids `Y`, and the restrictions to `X ∩ Y` and `X \ Y` have property `K_2`,
then so does the restriction to `X`. -/
theorem konigN_restrict_union {M : Matroid T} {X Y : Set T} (hX : X ⊆ M.E)
    (hY : ∀ C ⊆ X, M.IsCircuit C → C ⊆ Y ∨ Disjoint C Y) (h1 : KonigN (indepSys (M ↾ (X ∩ Y))) 2)
    (h2 : KonigN (indepSys (M ↾ (X \ Y))) 2) : KonigN (indepSys (M ↾ X)) 2 := by
  classical
  intro G hG
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  -- independence can be tested in both parts
  have hind : ∀ I ⊆ X, M.Indep (I ∩ Y) → M.Indep (I \ Y) → M.Indep I := by
    intro I hI h3 h4
    rw [Matroid.indep_iff_forall_subset_not_isCircuit (hI.trans hX)]
    intro C hC hC'
    rcases hY C (hC.trans hI) hC' with h5 | h5
    · exact hC'.dep.not_indep (h3.subset (Set.subset_inter hC h5))
    · exact hC'.dep.not_indep (h4.subset (Set.subset_sdiff.2 ⟨hC, h5⟩))
  -- the colouring for the edges with types in one part
  have part : ∀ p : T → Prop, KonigN (indepSys (M ↾ {t | t ∈ X ∧ p t})) 2 → ∃ c : {e : G.E // p (G.type e)} → Fin 2,
      Allowed (indepSys (M ↾ {t | t ∈ X ∧ p t})) (fun e : {e : G.E // p (G.type e)} => G.left e) (fun e => G.type e) c ∧
      Allowed (indepSys (M ↾ {t | t ∈ X ∧ p t})) (fun e : {e : G.E // p (G.type e)} => G.right e) (fun e => G.type e) c := by
    intro p hp
    have hsub : ∀ {V : Type} (f : G.E → V) (c : G.E → Fin 2), Allowed (indepSys (M ↾ X)) f G.type c →
        Allowed (indepSys (M ↾ {t | t ∈ X ∧ p t})) (fun e : {e : G.E // p (G.type e)} => f e) (fun e => G.type e)
          (fun e => c e) := by
      intro V f c hc v i
      have h3 := cnt_mem_restrict.1 (hc v i)
      refine cnt_mem_restrict.2 ⟨indepSys_isLowerSet M (cnt_le_of_injOn Subtype.val (fun e he =>
        (mem_cls_val f c v i e).1 he) Subtype.val_injective.injOn fun _ _ => rfl) h3.1, fun e he => ⟨?_, e.2⟩⟩
      exact h3.2 e ((mem_cls_val f c v i e).1 he)
    exact hp ⟨{e : G.E // p (G.type e)}, G.L, G.R, fun e => G.left e, fun e => G.right e, fun e => G.type e⟩
      ⟨fun v => ⟨_, hsub G.left l hl v⟩, fun v => ⟨_, hsub G.right r hr v⟩⟩
  obtain ⟨c₁, h3, h4⟩ := part (· ∈ Y) h1
  obtain ⟨c₂, h5, h6⟩ := part (· ∉ Y) h2
  let c : G.E → Fin 2 := fun e => if h : G.type e ∈ Y then c₁ ⟨e, h⟩ else c₂ ⟨e, h⟩
  have hcomb : ∀ {V : Type} (f : G.E → V), Allowed (indepSys (M ↾ {t | t ∈ X ∧ t ∈ Y}))
      (fun e : {e : G.E // G.type e ∈ Y} => f e) (fun e => G.type e) c₁ →
      Allowed (indepSys (M ↾ {t | t ∈ X ∧ t ∉ Y})) (fun e : {e : G.E // G.type e ∉ Y} => f e) (fun e => G.type e) c₂ →
      Allowed (indepSys (M ↾ X)) f G.type c := by
    intro V f h7 h8 v i
    have h7 := cnt_mem_restrict.1 (h7 v i)
    have h8 := cnt_mem_restrict.1 (h8 v i)
    rw [cnt_mem_indepSys] at h7 h8
    have m1 : ∀ e (he : e ∈ cls f c v i) (h : G.type e ∈ Y),
        (⟨e, h⟩ : {e : G.E // G.type e ∈ Y}) ∈ cls (fun e : {e : G.E // G.type e ∈ Y} => f e) c₁ v i := by
      intro e he h
      obtain ⟨h9, h10⟩ := mem_cls.1 he
      exact mem_cls.2 ⟨h9, by simpa only [c, h, dite_true] using h10⟩
    have m2 : ∀ e (he : e ∈ cls f c v i) (h : G.type e ∉ Y),
        (⟨e, h⟩ : {e : G.E // G.type e ∉ Y}) ∈ cls (fun e : {e : G.E // G.type e ∉ Y} => f e) c₂ v i := by
      intro e he h
      obtain ⟨h9, h10⟩ := mem_cls.1 he
      exact mem_cls.2 ⟨h9, by simpa only [c, h, dite_false] using h10⟩
    have hsX : ∀ e ∈ cls f c v i, G.type e ∈ X := fun e he => by
      by_cases h : G.type e ∈ Y
      · exact (h7.2 _ (m1 e he h)).1
      · exact (h8.2 _ (m2 e he h)).1
    rw [cnt_mem_restrict, cnt_mem_indepSys]
    refine ⟨⟨fun e he e' he' ht => ?_, hind _ ?_ (h7.1.2.subset ?_) (h8.1.2.subset ?_)⟩, hsX⟩
    · have he := Finset.mem_coe.1 he
      have he' := Finset.mem_coe.1 he'
      by_cases h : G.type e ∈ Y
      · exact congrArg Subtype.val (h7.1.1 (Finset.mem_coe.2 (m1 e he h)) (Finset.mem_coe.2 (m1 e' he' (ht ▸ h))) ht)
      · exact congrArg Subtype.val (h8.1.1 (Finset.mem_coe.2 (m2 e he h)) (Finset.mem_coe.2 (m2 e' he' (ht ▸ h))) ht)
    · rintro _ ⟨e, he, rfl⟩; exact hsX e (Finset.mem_coe.1 he)
    · rintro _ ⟨⟨e, he, rfl⟩, h⟩; exact ⟨_, Finset.mem_coe.2 (m1 e (Finset.mem_coe.1 he) h), rfl⟩
    · rintro _ ⟨⟨e, he, rfl⟩, h⟩; exact ⟨_, Finset.mem_coe.2 (m2 e (Finset.mem_coe.1 he) h), rfl⟩
  exact ⟨c, hcomb G.left h3 h5, hcomb G.right h4 h6⟩

/-- A matroid without property `K_2` has a connected restriction without it. -/
theorem exists_connected_restriction [Finite T] {M : Matroid T} (h : ¬ KonigN (indepSys M) 2) :
    ∃ X, X ⊆ M.E ∧ Connected (M ↾ X) ∧ ¬ KonigN (indepSys (M ↾ X)) 2 := by
  -- a minimal set whose restriction violates the property
  have key : ∀ (n : ℕ) (X : Set T), X.ncard = n → X ⊆ M.E → ¬ KonigN (indepSys (M ↾ X)) 2 →
      ∃ X, X ⊆ M.E ∧ Connected (M ↾ X) ∧ ¬ KonigN (indepSys (M ↾ X)) 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hn hX hK
      by_cases hconn : Connected (M ↾ X)
      · exact ⟨X, hX, hconn, hK⟩
      unfold Connected at hconn
      push Not at hconn
      obtain ⟨s, hs, t, ht, hst, hno⟩ := hconn
      -- the component of `s`
      let Y : Set T := {u | u = s ∨ ∃ C, (M ↾ X).IsCircuit C ∧ s ∈ C ∧ u ∈ C}
      have htY : t ∉ Y := by
        rintro (h | ⟨C, h1, h2, h3⟩)
        · exact hst h.symm
        · exact hno C h1 h2 h3
      have hY : ∀ C ⊆ X, M.IsCircuit C → C ⊆ Y ∨ Disjoint C Y := by
        intro C hC hC'
        by_cases hd : Disjoint C Y
        · exact .inr hd
        obtain ⟨u, hu, huY⟩ := Set.not_disjoint_iff.1 hd
        have hCr : (M ↾ X).IsCircuit C := (Matroid.restrict_isCircuit_iff hX).2 ⟨hC', hC⟩
        refine .inl fun v hv => ?_
        rcases huY with rfl | h1
        · exact .inr ⟨C, hCr, hu, hv⟩
        · exact .inr (common_circuit_trans h1 ⟨C, hCr, hu, hv⟩)
      by_cases h1 : KonigN (indepSys (M ↾ (X ∩ Y))) 2
      · have h2 : ¬ KonigN (indepSys (M ↾ (X \ Y))) 2 := fun h2 => hK (konigN_restrict_union hX hY h1 h2)
        refine ih _ ?_ _ rfl (Set.sdiff_subset.trans hX) h2
        rw [← hn]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h hs).2 (.inl rfl)⟩ (Set.toFinite _)
      · refine ih _ ?_ _ rfl (Set.inter_subset_left.trans hX) h1
        rw [← hn]
        exact Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun h => htY (h ht).2⟩ (Set.toFinite _)
  refine key _ M.E rfl subset_rfl ?_
  rwa [Matroid.restrict_ground_eq_self]

/-- **Theorem 11.** For a finite matroid `M` exactly one of the following holds.
* `M` has the Kőnig property. Then every `M`-typed graph whose stars are covered by two independent sets has a proper
  edge colouring with two colours.
* There is a constant `K` such that for every set `C` of triples of elements of a finite set `V` there is an `M`-typed
  graph with at most `K (|V| + |C|) |C|` edges, whose stars are covered by two independent sets, and which has a
  proper edge colouring with two colours if and only if `V` has a colouring with two colours without constant triple.

Since the 2-colourability of 3-uniform hypergraphs is NP-complete, the two-colour problem of `M` is NP-complete in the
second case. -/
theorem two_colour_dichotomy [Finite T] (M : Matroid T) : Konig M ∨ (¬ Konig M ∧ ∃ K : ℕ, ∀ (V C : Type) [Finite V]
    [Finite C] (x y z : C → V), ∃ G : TypedGraph T, Nat.card G.E ≤ (Nat.card V + Nat.card C) * Nat.card C * K ∧
      G.Coverable (indepSys M) 2 ∧ (G.Colourable (indepSys M) 2 ↔
        ∃ f : V → Fin 2, ∀ c, ¬ (f (x c) = f (y c) ∧ f (y c) = f (z c)))) := by
  classical
  by_cases hM : Konig M
  · exact .inl hM
  have h2 : ¬ KonigN (indepSys M) 2 := fun h => hM fun n => konigN_of_two (indepSys_isLowerSet M) h n
  obtain ⟨X, hX, hconn, hXK⟩ := exists_connected_restriction h2
  obtain ⟨K, hK⟩ := system_reduction hXK
  refine .inr ⟨hM, K * (2 * Nat.card T + 3), fun V C _ _ x y z => ?_⟩
  obtain ⟨W, ι, _, _, β, p, q, hpq, hcard, hiff⟩ := hK V C x y z
  obtain ⟨G, h3, h4, h5⟩ := realise hconn β p q hpq
  -- the types of the graph lie in `X`
  have hcov : G.Coverable (indepSys M) 2 :=
    ⟨fun v => (h4.1 v).imp fun c hc i => (cnt_mem_restrict.1 (hc i)).1,
      fun v => (h4.2 v).imp fun c hc i => (cnt_mem_restrict.1 (hc i)).1⟩
  have hty : ∀ e, G.type e ∈ X := by
    intro e
    obtain ⟨c, hc⟩ := h4.1 (G.left e)
    exact (cnt_mem_restrict.1 (hc (c e))).2 e (mem_cls.2 ⟨rfl, rfl⟩)
  refine ⟨G, ?_, hcov, ?_⟩
  · have h6 : Nat.card ι ≤ Nat.card (Port β) :=
      Nat.card_le_card_of_injective p fun i j h => Sum.inl_injective (hpq (a₁ := .inl i) (a₂ := .inl j) h)
    calc Nat.card G.E ≤ Nat.card (Port β) + Nat.card ι * (2 * Nat.card T + 2) := h3
      _ ≤ Nat.card (Port β) + Nat.card (Port β) * (2 * Nat.card T + 2) := by gcongr
      _ = Nat.card (Port β) * (2 * Nat.card T + 3) := by ring
      _ ≤ ((Nat.card V + Nat.card C) * Nat.card C * K) * (2 * Nat.card T + 3) := by gcongr
      _ = _ := by ring
  · rw [← hiff, ← h5]
    constructor
    · rintro ⟨c, h6, h7⟩
      exact ⟨c, fun v i => cnt_mem_restrict.2 ⟨h6 v i, fun e _ => hty e⟩,
        fun v i => cnt_mem_restrict.2 ⟨h7 v i, fun e _ => hty e⟩⟩
    · rintro ⟨c, h6, h7⟩
      exact ⟨c, fun v i => (cnt_mem_restrict.1 (h6 v i)).1, fun v i => (cnt_mem_restrict.1 (h7 v i)).1⟩

end Trailcore
