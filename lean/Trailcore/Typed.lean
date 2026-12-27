import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic

/-!
# Typed graphs and the reduction to two colours

A constraint is a set `D` of vectors in `T → ℕ`. A typed graph is a finite bipartite multigraph whose
edges carry types in `T`. A set of edges is allowed at a vertex if the vector that counts its types
belongs to `D`.

* `KonigN D n`: property `K_n` of Definition 0.2/0.3.
* `konigN_of_two`: Theorem 1.
-/

namespace Trailcore

open Classical in
/-- The vector that counts the types in a finite set of edges. -/
noncomputable def cnt {E T : Type*} (τ : E → T) (A : Finset E) : T → ℕ :=
  fun t => (A.filter (fun e => τ e = t)).card

section cnt
variable {E E' T : Type*} (τ : E → T)

theorem cnt_mono {A B : Finset E} (h : A ⊆ B) : cnt τ A ≤ cnt τ B := by
  classical
  exact fun t => Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem cnt_map (g : E' ↪ E) (A : Finset E') : cnt τ (A.map g) = cnt (τ ∘ g) A := by
  classical
  funext t
  simp only [cnt, Finset.filter_map, Finset.card_map]
  rfl

end cnt

open Classical in
/-- The colour class of colour `i` at the vertex `v`; `f` maps every edge to its end on one side. -/
noncomputable def cls {E V : Type*} [Finite E] {n : ℕ} (f : E → V) (c : E → Fin n) (v : V) (i : Fin n) :
    Finset E :=
  (Set.toFinite {e | f e = v ∧ c e = i}).toFinset

@[simp] theorem mem_cls {E V : Type*} [Finite E] {n : ℕ} {f : E → V} {c : E → Fin n} {v : V} {i : Fin n}
    {e : E} : e ∈ cls f c v i ↔ f e = v ∧ c e = i := by
  simp [cls]

/-- The colouring `c` is allowed at every vertex of one side. -/
def Allowed {E V T : Type*} [Finite E] {n : ℕ} (D : Set (T → ℕ)) (f : E → V) (τ : E → T)
    (c : E → Fin n) : Prop :=
  ∀ v i, cnt τ (cls f c v i) ∈ D

/-- A finite bipartite multigraph with typed edges. -/
structure TypedGraph (T : Type*) where
  /-- edges -/
  E : Type
  /-- left vertices -/
  L : Type
  /-- right vertices -/
  R : Type
  [finE : Finite E]
  [finL : Finite L]
  [finR : Finite R]
  /-- left end -/
  left : E → L
  /-- right end -/
  right : E → R
  /-- type -/
  type : E → T

attribute [instance] TypedGraph.finE TypedGraph.finL TypedGraph.finR

namespace TypedGraph
variable {T : Type*} (G : TypedGraph T) (D : Set (T → ℕ)) (n : ℕ)

/-- `cov(G) ≤ n`: the star of every vertex is a disjoint union of `n` allowed sets. -/
def Coverable : Prop :=
  (∀ v : G.L, ∃ c : G.E → Fin n, ∀ i, cnt G.type (cls G.left c v i) ∈ D) ∧
  (∀ v : G.R, ∃ c : G.E → Fin n, ∀ i, cnt G.type (cls G.right c v i) ∈ D)

/-- `χ_D(G) ≤ n`: there is a proper `n`-edge-colouring. -/
def Colourable : Prop :=
  ∃ c : G.E → Fin n, Allowed D G.left G.type c ∧ Allowed D G.right G.type c

theorem Colourable.coverable (h : G.Colourable D n) : G.Coverable D n := by
  obtain ⟨c, h1, h2⟩ := h
  exact ⟨fun v => ⟨c, h1 v⟩, fun v => ⟨c, h2 v⟩⟩

end TypedGraph

/-- Property `K_n`: every graph whose stars are coverable by `n` allowed sets is `n`-colourable. -/
def KonigN {T : Type*} (D : Set (T → ℕ)) (n : ℕ) : Prop :=
  ∀ G : TypedGraph T, G.Coverable D n → G.Colourable D n

/-- Independent choices at the vertices of one side combine to one map. -/
theorem exists_allowed {E V T : Type*} [Finite E] {n : ℕ} {D : Set (T → ℕ)} {f : E → V} {τ : E → T}
    (h : ∀ v, ∃ c : E → Fin n, ∀ i, cnt τ (cls f c v i) ∈ D) : ∃ c : E → Fin n, Allowed D f τ c := by
  choose c hc using h
  refine ⟨fun e => c (f e) e, fun v i => ?_⟩
  have : cls f (fun e => c (f e) e) v i = cls f (c v) v i := by
    ext e; simp only [mem_cls]
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  rw [this]; exact hc v i

/-- The two-colour hypothesis for a graph with possibly different types and constraints on its two
sides: it concerns all graphs formed from subsets of `E` with new vertices. -/
def TwoSided {E TL TR : Type} [Finite E] (DL : Set (TL → ℕ)) (DR : Set (TR → ℕ))
    (τL : E → TL) (τR : E → TR) : Prop :=
  ∀ (F : Finset E) (L R : Type) [Finite L] [Finite R] (fL : F → L) (fR : F → R) (l r : F → Fin 2),
    Allowed DL fL (fun e : F => τL e) l → Allowed DR fR (fun e : F => τR e) r →
    ∃ c : F → Fin 2, Allowed DL fL (fun e : F => τL e) c ∧ Allowed DR fR (fun e : F => τR e) c

section exchange
variable {E V T : Type} [Finite E]

/-- One side of the exchange step in the proof of Theorem 1. -/
private theorem allowed_exchange {n : ℕ} {D : Set (T → ℕ)} (hD : IsLowerSet D) {f : E → V} {τ : E → T}
    {l : E → Fin n} (hl : Allowed D f τ l) {i j : Fin n} (hij : i ≠ j) (F : Finset E)
    (hF : ∀ e, l e = i ∨ l e = j → e ∈ F) :
    ∃ (f' : F → V ⊕ E) (l' : F → Fin 2), Allowed D f' (fun e : F => τ e) l' ∧
      ∀ c : F → Fin 2, Allowed D f' (fun e : F => τ e) c →
        ∃ l₂ : E → Fin n, Allowed D f τ l₂ ∧ (∀ e, l e ≠ i → l e ≠ j → l₂ e = l e) ∧
          ∀ (e : E) (h : e ∈ F), l e = i ∨ l e = j → l₂ e = if c ⟨e, h⟩ = 0 then i else j := by
  classical
  let g : F ↪ E := Function.Embedding.subtype _
  let f' : F → V ⊕ E := fun e => if l e = i ∨ l e = j then .inl (f e) else .inr e
  let l' : F → Fin 2 := fun e => if l e = i then 0 else 1
  have hcm : ∀ A : Finset F, cnt (fun e : F => τ e) A = cnt τ (A.map g) := fun A => (cnt_map τ g A).symm
  refine ⟨f', l', ?_, ?_⟩
  · rintro (v | e₀) k
    · rw [hcm]
      refine hD (cnt_mono τ ?_) (hl v (if k = 0 then i else j))
      intro e he
      obtain ⟨⟨e, heF⟩, he', rfl⟩ := Finset.mem_map.1 he
      obtain ⟨h1, h2⟩ := mem_cls.1 he'
      refine mem_cls.2 ?_
      by_cases hc : l e = i ∨ l e = j
      · simp only [f', hc, ite_true, Sum.inl.injEq] at h1
        refine ⟨h1, ?_⟩
        show l e = _
        rcases hc with hc | hc
        · simp only [l', hc, ite_true] at h2; simp [← h2, hc]
        · have : l e ≠ i := fun h => hij (h ▸ hc)
          simp only [l', this, ite_false] at h2; simp [← h2, hc]
      · simp [f', hc] at h1
    · rw [hcm]
      refine hD (cnt_mono τ ?_) (hl (f e₀) (l e₀))
      intro e he
      obtain ⟨⟨e, heF⟩, he', rfl⟩ := Finset.mem_map.1 he
      obtain ⟨h1, _⟩ := mem_cls.1 he'
      refine mem_cls.2 ?_
      by_cases hc : l e = i ∨ l e = j
      · simp [f', hc] at h1
      · simp only [f', hc, ite_false, Sum.inr.injEq] at h1
        subst h1; exact ⟨rfl, rfl⟩
  · intro c hc
    let l₂ : E → Fin n := fun e =>
      if h : l e = i ∨ l e = j then (if c ⟨e, hF e h⟩ = 0 then i else j) else l e
    have hin : ∀ e (h : l e = i ∨ l e = j), l₂ e = if c ⟨e, hF e h⟩ = 0 then i else j := by
      intro e h; simp only [l₂, h, dite_eq_left]
    have hout : ∀ e, ¬ (l e = i ∨ l e = j) → l₂ e = l e := by
      intro e h; simp only [l₂, h, dite_eq_right, not_false_iff]
    refine ⟨l₂, fun v k => ?_, fun e h1 h2 => hout e (by tauto), fun e _ h => hin e h⟩
    by_cases hk : k = i ∨ k = j
    · -- the class comes from the two-coloured graph
      have hsub : cls f l₂ v k ⊆ (cls f' c (.inl v) (if k = i then 0 else 1)).map g := by
        intro e he
        obtain ⟨h1, h2⟩ := mem_cls.1 he
        have hc' : l e = i ∨ l e = j := by
          by_contra hcon; rw [hout e hcon] at h2; exact hcon (h2 ▸ hk)
        rw [hin e hc'] at h2
        refine Finset.mem_map.2 ⟨⟨e, hF e hc'⟩, mem_cls.2 ⟨?_, ?_⟩, rfl⟩
        · simp only [f', hc', ite_true, h1]
        · by_cases h0 : c ⟨e, hF e hc'⟩ = 0
          · simp only [h0, ite_true] at h2; simp [h0, ← h2]
          · simp only [h0, ite_false] at h2
            have : k ≠ i := fun h => hij (h ▸ h2.symm)
            rw [ite_eq_right this]; omega
      refine hD (cnt_mono τ hsub) ?_
      rw [← hcm]; exact hc _ _
    · have hsub : cls f l₂ v k ⊆ cls f l v k := by
        intro e he
        obtain ⟨h1, h2⟩ := mem_cls.1 he
        refine mem_cls.2 ⟨h1, ?_⟩
        by_cases hc' : l e = i ∨ l e = j
        · rw [hin e hc'] at h2
          exfalso; apply hk; rw [← h2]; split_ifs <;> simp
        · rw [← hout e hc']; exact h2
      exact hD (cnt_mono τ hsub) (hl v k)

end exchange

/-- The exchange argument of Theorem 1, for a graph with separate types and constraints on both sides. -/
theorem TwoSided.colour {E TL TR L R : Type} [Finite E] [Finite L] [Finite R]
    {DL : Set (TL → ℕ)} {DR : Set (TR → ℕ)} (hDL : IsLowerSet DL) (hDR : IsLowerSet DR)
    {τL : E → TL} {τR : E → TR} (H : TwoSided DL DR τL τR) (fL : E → L) (fR : E → R) {n : ℕ}
    {l r : E → Fin n} (hl : Allowed DL fL τL l) (hr : Allowed DR fR τR r) :
    ∃ c : E → Fin n, Allowed DL fL τL c ∧ Allowed DR fR τR c := by
  classical
  have := Fintype.ofFinite E
  -- choose the two local colourings with the largest agreement
  let A : Finset ((E → Fin n) × (E → Fin n)) :=
    Finset.univ.filter fun p => Allowed DL fL τL p.1 ∧ Allowed DR fR τR p.2
  let agree : (E → Fin n) × (E → Fin n) → Finset E := fun p => Finset.univ.filter fun e => p.1 e = p.2 e
  obtain ⟨⟨l, r⟩, hmem, hmax⟩ := A.exists_max_image (fun p => (agree p).card)
    ⟨(l, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, hr⟩⟩
  obtain ⟨hl, hr⟩ := (Finset.mem_filter.1 hmem).2
  change Allowed DL fL τL l at hl
  change Allowed DR fR τR r at hr
  by_cases hall : ∀ e, l e = r e
  · obtain rfl : l = r := funext hall
    exact ⟨l, hl, hr⟩
  exfalso
  push Not at hall
  obtain ⟨e₀, hne⟩ := hall
  set i := l e₀ with hi
  set j := r e₀ with hj
  let F : Finset E := Finset.univ.filter fun e => (l e = i ∨ l e = j) ∨ (r e = i ∨ r e = j)
  obtain ⟨fL', l', hl', hL⟩ := allowed_exchange hDL hl hne F
    (fun e h => Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl h⟩)
  obtain ⟨fR', r', hr', hR⟩ := allowed_exchange hDR hr hne F
    (fun e h => Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr h⟩)
  obtain ⟨c, hcL, hcR⟩ := H F _ _ fL' fR' l' r' hl' hr'
  obtain ⟨l₂, h1, h2, h3⟩ := hL c hcL
  obtain ⟨r₂, h4, h5, h6⟩ := hR c hcR
  have hlt : (agree (l, r)).card < (agree (l₂, r₂)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨e₀, ?_, ?_⟩
      · have hF : e₀ ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (.inl rfl)⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        show l₂ e₀ = r₂ e₀
        rw [h3 e₀ hF (.inl rfl), h6 e₀ hF (.inr rfl)]
      · intro h; exact hne (Finset.mem_filter.1 h).2
    · intro e he
      have he : l e = r e := (Finset.mem_filter.1 he).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show l₂ e = r₂ e
      by_cases hc : l e = i ∨ l e = j
      · have hF : e ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl hc⟩
        rw [h3 e hF hc, h6 e hF (he ▸ hc)]
      · rw [h2 e (by tauto) (by tauto), h5 e (by rw [← he]; tauto) (by rw [← he]; tauto), he]
  have := hmax (l₂, r₂) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h4⟩)
  omega

/-- **Theorem 1.** For a down-closed constraint, `K_2` implies `K_n` for every `n`. -/
theorem konigN_of_two {T : Type} {D : Set (T → ℕ)} (hD : IsLowerSet D) (h : KonigN D 2) (n : ℕ) :
    KonigN D n := by
  intro G hG
  obtain ⟨l, hl⟩ := exists_allowed hG.1
  obtain ⟨r, hr⟩ := exists_allowed hG.2
  refine TwoSided.colour hD hD ?_ G.left G.right hl hr
  intro F L R _ _ fL fR l r hl hr
  exact h ⟨F, L, R, fL, fR, fun e => G.type e⟩ ⟨fun v => ⟨l, hl v⟩, fun v => ⟨r, hr v⟩⟩

end Trailcore
