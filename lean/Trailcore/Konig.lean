import Trailcore.Typed
import Trailcore.Map

/-!
# The Kőnig property of matroids

* `indepSys M`: the constraint "types are distinct and form an independent set of `M`".
* `splits M B B'`: the valid splits of the block minor determined by two bases (Definition 0.4).
* `Reroutable M`: the valid splits of every block minor contain a rerouting system.
* `Reroutable.konigN`: Corollary 13.3 (which contains Corollary 4.2(a)).
* `Reroutable.common_cover`: the covering equality for two matroids (Corollary 4.2(b)).
* `konig_edge_colouring`: Kőnig's theorem.
-/

namespace Trailcore

variable {T : Type}

/-- The vectors allowed by a matroid: every type occurs at most once and the types are independent. -/
def indepSys (M : Matroid T) : Set (T → ℕ) := {x | (∀ t, x t ≤ 1) ∧ M.Indep {t | x t ≠ 0}}

theorem indepSys_isLowerSet (M : Matroid T) : IsLowerSet (indepSys M) := by
  rintro x y hxy ⟨h1, h2⟩
  refine ⟨fun t => (hxy t).trans (h1 t), h2.subset fun t ht => ?_⟩
  have h3 : y t ≤ x t := hxy t
  have h4 : y t ≠ 0 := ht
  show x t ≠ 0
  omega

/-- `M` has the Kőnig property. Types that are loops never occur in a coverable graph. -/
def Konig (M : Matroid T) : Prop := ∀ n, KonigN (indepSys M) n

theorem cnt_mem_indepSys {E : Type*} {M : Matroid T} {τ : E → T} {A : Finset E} :
    cnt τ A ∈ indepSys M ↔ Set.InjOn τ A ∧ M.Indep (τ '' A) := by
  classical
  have h1 : (∀ t, cnt τ A t ≤ 1) ↔ Set.InjOn τ A := by
    simp only [cnt, Finset.card_le_one, Finset.mem_filter]
    constructor
    · intro h e he e' he' hee; exact h (τ e) e ⟨he, rfl⟩ e' ⟨he', hee.symm⟩
    · rintro h t e ⟨he, rfl⟩ e' ⟨he', h2⟩; exact h he he' h2.symm
  have h2 : {t | cnt τ A t ≠ 0} = τ '' A := by
    ext t
    simp only [cnt, Set.mem_ofPred_eq, ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Set.mem_image, Finset.mem_coe]
    push Not; rfl
  show (_ ∧ _) ↔ _
  rw [h1, h2]

section
variable [DecidableEq T]

/-- The valid splits of the block minor determined by the bases `B` and `B'`: subsets `X` of `B ∆ B'`
such that `Z ∪ X` and `Z ∪ (S \ X)` are bases, where `Z = B ∩ B'` and `S = B ∆ B'`. -/
def splits (M : Matroid T) (B B' : Finset T) : Set (Finset T) :=
  {X | X ⊆ symmDiff B B' ∧ M.IsBase ((B ∩ B' ∪ X : Finset T) : Set T) ∧
    M.IsBase ((B ∩ B' ∪ (symmDiff B B' \ X) : Finset T) : Set T)}

/-- The valid splits of every block minor contain a rerouting system. -/
def Reroutable (M : Matroid T) : Prop :=
  ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) →
    ∃ C ⊆ splits M B B', IsRerouting (symmDiff B B') C

/-- One side of Lemma 3.2: the stars on one side, each covered by two independent sets, become the
nodes of a gluing. -/
theorem Reroutable.exists_system [Finite T] {M : Matroid T} (hM : Reroutable M) {E V : Type}
    [Finite E] [Finite V] (f : E → V) (τ : E → T) (l : E → Fin 2) (hl : Allowed (indepSys M) f τ l) :
    ∃ (P : Type) (_ : DecidableEq P) (S : Finset P) (C : Set (Finset P)) (a : E → P),
      IsRerouting S C ∧ Function.Injective a ∧ (∀ e, a e ∈ S) ∧
      ∀ X ∈ C, ∀ (v : V) (A : Finset E), (∀ e, e ∈ A ↔ f e = v ∧ a e ∈ X) →
        cnt τ A ∈ indepSys M := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite T
  -- extend the two classes at every vertex to bases
  have hB : ∀ (v : V) (i : Fin 2), ∃ B : Finset T, M.IsBase (B : Set T) ∧
      ∀ e ∈ cls f l v i, τ e ∈ B := by
    intro v i
    obtain ⟨B, hB, hsub⟩ := (cnt_mem_indepSys.1 (hl v i)).2.exists_isBase_superset
    exact ⟨(Set.toFinite B).toFinset, by simpa using hB, fun e he => by
      simpa using hsub ⟨e, he, rfl⟩⟩
  choose B hB hBl using hB
  have hBe : ∀ e, τ e ∈ B (f e) (l e) := fun e => hBl _ _ e (mem_cls.2 ⟨rfl, rfl⟩)
  have hinj : ∀ e e', f e = f e' → l e = l e' → τ e = τ e' → e = e' := by
    intro e e' h1 h2 h3
    exact (cnt_mem_indepSys.1 (hl (f e) (l e))).1 (mem_cls.2 ⟨rfl, rfl⟩)
      (mem_cls.2 ⟨h1.symm, h2.symm⟩) h3
  let Z : V → Finset T := fun v => B v 0 ∩ B v 1
  let D : V → Finset T := fun v => symmDiff (B v 0) (B v 1)
  have hZD : ∀ e, τ e ∉ Z (f e) → τ e ∈ D (f e) := by
    intro e h
    have := hBe e
    simp only [Z, D, Finset.mem_inter, Finset.mem_symmDiff] at h ⊢
    rcases Fin.exists_fin_two.1 ⟨l e, rfl⟩ with h0 | h0 <;> rw [h0] at this <;> tauto
  choose C₀ hC₀ hR₀ using fun v => hM (B v 0) (B v 1) (hB v 0) (hB v 1)
  -- nodes: one for the block minor at `v`, one with two ports for every common element
  let two : Finset (T ⊕ Bool) := {.inr false, .inr true}
  let σ : T ⊕ Bool → T ⊕ Bool := Sum.map id not
  let S : V × Option T → Finset (T ⊕ Bool) := fun w =>
    match w.2 with
    | none => (D w.1).map .inl
    | some z => if z ∈ Z w.1 then two else ∅
  let C : V × Option T → Set (Finset (T ⊕ Bool)) := fun w =>
    match w.2 with
    | none => mapFamily .inl (C₀ w.1)
    | some _ => {X | X ⊆ S w ∧ ∀ p ∈ S w, (p ∈ X ↔ σ p ∉ X)}
  have hC : ∀ w, IsRerouting (S w) (C w) := by
    rintro ⟨v, _ | z⟩
    · exact (hR₀ v).map _
    · refine isRerouting_of_pairing _ σ ?_ ?_ ?_ <;> intro p hp <;> by_cases hz : z ∈ Z v
      all_goals simp only [S, hz, ite_true, ite_false, two, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty] at hp ⊢
      all_goals rcases hp with rfl | rfl <;> simp [σ]
  let a : E → (V × Option T) × (T ⊕ Bool) := fun e =>
    if τ e ∈ Z (f e) then ((f e, some (τ e)), .inr (l e == 1)) else ((f e, none), .inl (τ e))
  have haZ : ∀ e, τ e ∈ Z (f e) → a e = ((f e, some (τ e)), .inr (l e == 1)) := fun e h => by
    simp only [a, h, ite_true]
  have haD : ∀ e, τ e ∉ Z (f e) → a e = ((f e, none), .inl (τ e)) := fun e h => by
    simp only [a, h, ite_false]
  have hl2 : ∀ e e', (l e == 1) = (l e' == 1) → l e = l e' := by
    intro e e' h
    generalize l e = x at h ⊢
    generalize l e' = y at h ⊢
    revert x y; decide
  refine ⟨_, inferInstance, glue S, prodFamily S C, a, IsRerouting.prod hC, ?_, ?_, ?_⟩
  · intro e e' h
    by_cases h1 : τ e ∈ Z (f e) <;> by_cases h2 : τ e' ∈ Z (f e')
    · rw [haZ e h1, haZ e' h2] at h
      simp only [Prod.mk.injEq, Option.some.injEq, Sum.inr.injEq] at h
      exact hinj e e' h.1.1 (hl2 _ _ h.2) h.1.2
    · rw [haZ e h1, haD e' h2] at h; simp at h
    · rw [haD e h1, haZ e' h2] at h; simp at h
    · rw [haD e h1, haD e' h2] at h
      simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at h
      refine hinj e e' h.1 ?_ h.2
      -- the type lies in only one of the two bases
      have h3 := hBe e
      have h4 := hBe e'
      rw [← h.1, ← h.2] at h4
      by_contra hne
      apply h1
      generalize l e = x at *
      generalize l e' = y at *
      simp only [Z, Finset.mem_inter]
      fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | exact ⟨h3, h4⟩ | exact ⟨h4, h3⟩
  · intro e
    rw [mem_glue]
    by_cases h : τ e ∈ Z (f e)
    · rw [haZ e h]; simp only [S, h, ite_true, two]; cases (l e == 1) <;> simp
    · rw [haD e h]; simp only [S, Finset.mem_map]; exact ⟨τ e, hZD e h, rfl⟩
  · rintro X ⟨_, hX⟩ v A hA
    obtain ⟨X₀, hX₀, hsl⟩ := hX (v, none)
    have hX₀' := hC₀ v hX₀
    rw [cnt_mem_indepSys]
    constructor
    · intro e he e' he' hτ
      obtain ⟨h1, h2⟩ := (hA e).1 he
      obtain ⟨h1', h2'⟩ := (hA e').1 he'
      by_cases hz : τ e ∈ Z (f e)
      · have hz' : τ e' ∈ Z (f e') := by rw [← hτ, h1', ← h1]; exact hz
        rw [haZ e hz] at h2
        rw [haZ e' hz'] at h2'
        rw [h1, hτ] at h2
        rw [h1'] at h2'
        obtain ⟨_, h3⟩ := hX (v, some (τ e'))
        have h4 := h3 (.inr (l e == 1)) (by
          have : τ e' ∈ Z v := by rw [← h1']; exact hz'
          simp only [S, this, ite_true, two]; cases (l e == 1) <;> simp)
        rw [mem_slice] at h4
        have h5 := h4.1 h2
        rw [mem_slice] at h5
        refine hinj e e' (h1.trans h1'.symm) (hl2 _ _ ?_) hτ
        by_contra hne
        apply h5
        have : (l e' == 1) = !(l e == 1) := by
          revert hne; cases (l e == 1) <;> cases (l e' == 1) <;> simp
        rw [this] at h2'
        exact h2'
      · have hz' : τ e' ∉ Z (f e') := by rw [← hτ, h1', ← h1]; exact hz
        have h3 := hBe e
        have h4 := hBe e'
        rw [h1'] at h4; rw [h1] at h3 hz
        refine hinj e e' (h1.trans h1'.symm) ?_ hτ
        by_contra hne
        apply hz
        rw [← hτ] at h4
        generalize l e = x at *
        generalize l e' = y at *
        simp only [Z, Finset.mem_inter]
        fin_cases x <;> fin_cases y <;> first | exact absurd rfl hne | exact ⟨h3, h4⟩ | exact ⟨h4, h3⟩
    · refine hX₀'.2.1.indep.subset ?_
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨h1, h2⟩ := (hA e).1 he
      by_cases hz : τ e ∈ Z (f e)
      · rw [h1] at hz; exact Finset.mem_coe.2 (Finset.mem_union_left _ hz)
      · rw [haD e hz, h1] at h2
        have : Sum.inl (τ e) ∈ slice X (v, none) := mem_slice.2 h2
        rw [hsl] at this
        obtain ⟨x, hx, e1⟩ := Finset.mem_map.1 this
        have : x = τ e := Sum.inl_injective e1
        exact Finset.mem_coe.2 (Finset.mem_union_right _ (this ▸ hx))

end

/-- Two colours suffice for two reroutable matroids, one for each side. -/
theorem Reroutable.twoSided [Finite T] {T' : Type} [Finite T'] [DecidableEq T] [DecidableEq T']
    {M : Matroid T} {M' : Matroid T'} (hM : Reroutable M) (hM' : Reroutable M')
    {E : Type} [Finite E] (τL : E → T) (τR : E → T') :
    TwoSided (indepSys M) (indepSys M') τL τR := by
  classical
  intro F L R _ _ fL fR l r hl hr
  obtain ⟨P, _, S, C, a, hC, ha, haS, hX⟩ := hM.exists_system fL _ l hl
  obtain ⟨Q, _, S', C', b, hC', hb, hbS, hY⟩ := hM'.exists_system fR _ r hr
  obtain ⟨X, hXC, Y, hYC, h⟩ := exists_proper_pair hC hC' a b ha hb haS hbS
  refine ⟨fun e => if a e ∈ X then 0 else 1, fun v i => ?_, fun v i => ?_⟩
  · by_cases hi : i = 0
    · refine hX X hXC v _ fun e => ?_
      rw [mem_cls, hi]; by_cases h1 : a e ∈ X <;> simp [h1]
    · refine hX (S \ X) (hC.compl X hXC) v _ fun e => ?_
      have hi : i = 1 := by omega
      rw [mem_cls, hi]; by_cases h1 : a e ∈ X <;> simp [h1, haS e]
  · by_cases hi : i = 0
    · refine hY (S' \ Y) (hC'.compl Y hYC) v _ fun e => ?_
      have := h e
      rw [mem_cls, hi]; by_cases h1 : a e ∈ X
      · have h2 := this.1 h1; simp [h1, h2, hbS e]
      · have h2 : b e ∈ Y := by tauto
        simp [h1, h2]
    · refine hY Y hYC v _ fun e => ?_
      have hi : i = 1 := by omega
      have := h e
      rw [mem_cls, hi]; by_cases h1 : a e ∈ X
      · have h2 := this.1 h1; simp [h1, h2]
      · have h2 : b e ∈ Y := by tauto
        simp [h1, h2]

/-- **Corollary 13.3.** If the valid splits of every block minor contain a rerouting system, then the
matroid has the Kőnig property. -/
theorem Reroutable.konig [Finite T] [DecidableEq T] {M : Matroid T} (hM : Reroutable M) : Konig M := by
  intro n
  refine konigN_of_two (indepSys_isLowerSet M) ?_ n
  intro G hG
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  exact TwoSided.colour (indepSys_isLowerSet M) (indepSys_isLowerSet M) (hM.twoSided hM _ _)
    G.left G.right hl hr

/-- **Corollary 4.2(b)/13.3.** For two reroutable matroids on one ground set: if the ground set can be
partitioned into `n` independent sets of each matroid, it can be partitioned into `n` common
independent sets. -/
theorem Reroutable.common_cover [Finite T] [DecidableEq T] {M M' : Matroid T} (hM : Reroutable M)
    (hM' : Reroutable M') {n : ℕ} (l r : T → Fin n) (hl : ∀ i, M.Indep {t | l t = i})
    (hr : ∀ i, M'.Indep {t | r t = i}) :
    ∃ c : T → Fin n, ∀ i, M.Indep {t | c t = i} ∧ M'.Indep {t | c t = i} := by
  have key : ∀ (N : Matroid T) (c : T → Fin n), Allowed (indepSys N) (fun _ => ()) id c ↔
      ∀ i, N.Indep {t | c t = i} := by
    intro N c
    simp only [Allowed, cnt_mem_indepSys, id, Set.image_id']
    have : ∀ i, ((cls (fun _ : T => ()) c () i : Finset T) : Set T) = {t | c t = i} := by
      intro i; ext t; simp
    simp [this, Set.InjOn]
  obtain ⟨c, h1, h2⟩ := TwoSided.colour (indepSys_isLowerSet M) (indepSys_isLowerSet M')
    (hM.twoSided hM' id id) (fun _ => ()) (fun _ => ()) ((key M l).2 hl) ((key M' r).2 hr)
  exact ⟨c, fun i => ⟨(key M c).1 h1 i, (key M' c).1 h2 i⟩⟩

end Trailcore
