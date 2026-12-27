import Trailcore.Core

/-!
# Products of rerouting systems

The product of a finite family of rerouting systems is a rerouting system. Together with
`IsRerouting.exists_proper` this is Theorem 13 for gluings with any number of nodes.
-/

namespace Trailcore

variable {V β : Type*} [DecidableEq V]

section
variable [DecidableEq β]

/-- The part of a set of ports at the node `v`. -/
def slice (X : Finset (V × β)) (v : V) : Finset β := (X.filter (fun x => x.1 = v)).image Prod.snd

@[simp] theorem mem_slice {X : Finset (V × β)} {v : V} {b : β} : b ∈ slice X v ↔ (v, b) ∈ X := by
  simp only [slice, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a, c⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(v, b), ⟨h, rfl⟩, rfl⟩

/-- The common ground set of the nodes. -/
def glue [Fintype V] (S : V → Finset β) : Finset (V × β) :=
  Finset.univ.biUnion fun v => (S v).map ⟨Prod.mk v, fun _ _ h => (Prod.ext_iff.1 h).2⟩

@[simp] theorem mem_glue [Fintype V] {S : V → Finset β} {x : V × β} : x ∈ glue S ↔ x.2 ∈ S x.1 := by
  obtain ⟨v, b⟩ := x
  simp only [glue, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · rintro ⟨_, _, h, e⟩; cases e; exact h
  · intro h; exact ⟨v, b, h, rfl⟩

/-- The product family. -/
def prodFamily [Fintype V] (S : V → Finset β) (C : V → Set (Finset β)) : Set (Finset (V × β)) :=
  {X | X ⊆ glue S ∧ ∀ v, slice X v ∈ C v}

end

/-- The passes of a word at the node `v`. -/
def wslice (s : Word (V × β)) (v : V) : Word β :=
  s.filterMap fun x => if x.1.1 = v then some (x.1.2, x.2.2) else none

/-- Every pass enters and leaves the same node. -/
def Local (s : Word (V × β)) : Prop := ∀ x ∈ s, x.1.1 = x.2.1

theorem mem_fst_wslice {s : Word (V × β)} {v : V} {b : β} :
    b ∈ (wslice s v).map Prod.fst ↔ (v, b) ∈ s.map Prod.fst := by
  simp only [wslice, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨y, ⟨x, hx, h⟩, rfl⟩
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    exact ⟨x, hx, by rw [← hv]⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨(x.1.2, x.2.2), ⟨x, hx, ?_⟩, ?_⟩ <;> simp [h]

theorem mem_snd_wslice {s : Word (V × β)} (hs : Local s) {v : V} {b : β} :
    b ∈ (wslice s v).map Prod.snd ↔ (v, b) ∈ s.map Prod.snd := by
  simp only [wslice, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨y, ⟨x, hx, h⟩, rfl⟩
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    exact ⟨x, hx, by rw [← hv, hs x hx]⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨(x.1.2, x.2.2), ⟨x, hx, ?_⟩, ?_⟩
    · rw [ite_eq_left]; rw [hs x hx, h]
    · simp [h]

theorem wslice_append (s t : Word (V × β)) (v : V) : wslice (s ++ t) v = wslice s v ++ wslice t v :=
  List.filterMap_append

theorem wslice_sublist {s t : Word (V × β)} (h : List.Sublist s t) (v : V) :
    List.Sublist (wslice s v) (wslice t v) := h.filterMap _

theorem Jump.length_lt {P : Type*} {s s' : Word P} (h : Jump s s') : s'.length < s.length := by
  cases h; simp

theorem Shortcut.length_lt {P : Type*} {s s' : Word P} (h : Shortcut s s') : s'.length < s.length := by
  induction h with
  | single h => exact h.length_lt
  | tail _ h ih => exact h.length_lt.trans ih

/-- A jump at one node lifts to a jump of the whole word. -/
theorem Jump.lift {s : Word (V × β)} (hs : Local s) {v : V} {t' : Word β}
    (h : Jump (wslice s v) t') :
    ∃ s', Jump s s' ∧ Local s' ∧ wslice s' v = t' ∧
      ∀ w, w ≠ v → List.Sublist (wslice s' w) (wslice s w) := by
  generalize ht : wslice s v = t at h
  cases h with
  | mk u v₀ t₀ p q p' q' =>
    unfold wslice at ht
    rw [List.filterMap_eq_append_iff] at ht
    obtain ⟨U, R, rfl, hU, hR⟩ := ht
    rw [List.filterMap_eq_cons_iff] at hR
    obtain ⟨A, x, R₁, rfl, hA, hx, hR₁⟩ := hR
    rw [List.filterMap_eq_append_iff] at hR₁
    obtain ⟨V₀, R₂, rfl, hV₀, hR₂⟩ := hR₁
    rw [List.filterMap_eq_cons_iff] at hR₂
    obtain ⟨B, y, T, rfl, hB, hy, hT⟩ := hR₂
    split_ifs at hx with hxv
    split_ifs at hy with hyv
    have hx' := Option.some.inj hx
    have hy' := Option.some.inj hy
    simp only [Prod.mk.injEq] at hx' hy'
    have hylocal := hs y (by simp)
    refine ⟨(U ++ A) ++ (x.1, y.2) :: T, ?_, ?_, ?_, ?_⟩
    · have := Jump.mk (U ++ A) (V₀ ++ B) T x.1 x.2 y.1 y.2
      simpa using this
    · intro z hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with (hz | hz) | rfl | hz
      · exact hs z (by simp [hz])
      · exact hs z (by simp [hz])
      · show x.1.1 = y.2.1; rw [hxv, ← hylocal, hyv]
      · exact hs z (by simp [hz])
    · have hA' : List.filterMap (fun x : (V × β) × (V × β) =>
          if x.1.1 = v then some (x.1.2, x.2.2) else none) A = [] := by
        rw [List.filterMap_eq_nil_iff]; exact hA
      unfold wslice
      rw [List.filterMap_append, List.filterMap_append, hU, hA', List.filterMap_cons]
      simp [hxv, hx'.1, hy'.2, hT]
    · intro w hw
      have hxw : x.1.1 ≠ w := fun e => hw (e ▸ hxv)
      unfold wslice
      simp only [List.filterMap_append, List.filterMap_cons, hxw, ite_false, List.append_assoc]
      refine List.Sublist.append_left (List.Sublist.append_left ?_ _) _
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      have hyw : y.1.1 ≠ w := fun e => hw (e ▸ hyv)
      simp [hyw]

theorem Shortcut.lift {s : Word (V × β)} (hs : Local s) {v : V} {t' : Word β}
    (h : Shortcut (wslice s v) t') :
    ∃ s', Shortcut s s' ∧ Local s' ∧ wslice s' v = t' ∧
      ∀ w, w ≠ v → List.Sublist (wslice s' w) (wslice s w) := by
  induction h with
  | single h =>
    obtain ⟨s', h1, h2⟩ := h.lift hs
    exact ⟨s', .single h1, h2⟩
  | tail _ h ih =>
    obtain ⟨s₁, h1, h2, h3, h4⟩ := ih
    subst h3
    obtain ⟨s', h5, h6, h7, h8⟩ := h.lift h2
    exact ⟨s', .tail h1 h5, h6, h7, fun w hw => (h8 w hw).trans (h4 w hw)⟩

section
variable [DecidableEq β]

theorem slice_exch {X : Finset (V × β)} {s : Word (V × β)} (hs : Local s) (v : V) :
    slice (exch X s) v = exch (slice X v) (wslice s v) := by
  ext b
  simp only [mem_slice, exch, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
    mem_fst_wslice, mem_snd_wslice hs]

theorem Tame.sublist {P : Type*} [DecidableEq P] {C : Set (Finset P)} {X : Finset P} {s : Word P}
    (h : Tame C X s) : ∀ s', List.Sublist s' s → Tame C X s' := by
  have aux : ∀ {s s' : Word P}, List.Sublist s' s →
      s' = s ∨ ∃ u x v, s = u ++ x :: v ∧ List.Sublist s' (u ++ v) := by
    intro s s' h
    induction h with
    | slnil => exact .inl rfl
    | cons a h _ => exact .inr ⟨[], a, _, rfl, h⟩
    | cons_cons a h ih =>
      rcases ih with rfl | ⟨u, x, v, rfl, h'⟩
      · exact .inl rfl
      · exact .inr ⟨a :: u, x, v, rfl, h'.cons_cons a⟩
  induction h with
  | good s hdel h ih =>
    intro s' hs'
    rcases aux hs' with rfl | ⟨u, x, v, e, h'⟩
    · exact .good _ hdel h
    · exact ih u x v e s' h'
  | short s t hdel h1 h2 ih _ =>
    intro s' hs'
    rcases aux hs' with rfl | ⟨u, x, v, e, h'⟩
    · exact .short _ t hdel h1 h2
    · exact ih u x v e s' h'

theorem tame_prod [Fintype V] {S : V → Finset β} {C : V → Set (Finset β)}
    (hsub : ∀ v, ∀ X ∈ C v, X ⊆ S v) {X : Finset (V × β)} :
    ∀ s, Local s → (∀ v, Tame (C v) (slice X v) (wslice s v)) → Tame (prodFamily S C) X s := by
  suffices H : ∀ n, ∀ s, s.length = n → Local s → (∀ v, Tame (C v) (slice X v) (wslice s v)) →
      Tame (prodFamily S C) X s from fun s => H _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn hs hT
    have hdel : ∀ u x v, s = u ++ x :: v → Tame (prodFamily S C) X (u ++ v) := by
      rintro u x v rfl
      have hsl : List.Sublist (u ++ v) (u ++ x :: v) := (List.sublist_cons_self x v).append_left u
      exact ih _ (by simp at hn ⊢; omega) _ rfl (fun y hy => hs y (hsl.subset hy))
        fun w => (hT w).sublist _ (wslice_sublist hsl w)
    by_cases hall : ∀ v, exch (slice X v) (wslice s v) ∈ C v
    · refine .good s hdel ⟨fun x hx => ?_, fun v => ?_⟩
      · obtain ⟨v, b⟩ := x
        rw [mem_glue]
        refine hsub v _ (hall v) ?_
        rw [← slice_exch hs]; exact mem_slice.2 hx
      · rw [slice_exch hs]; exact hall v
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      cases hT v with
      | good _ _ h => exact absurd h hv
      | short _ t' _ h1 h2 =>
        obtain ⟨s', h3, h4, h5, h6⟩ := h1.lift hs
        refine .short s s' hdel h3 (ih _ (hn ▸ h3.length_lt) _ rfl h4 fun w => ?_)
        by_cases hw : w = v
        · subst hw; rw [h5]; exact h2
        · exact (hT w).sublist _ (h6 w hw)

/-- **Products of rerouting systems are rerouting systems.** -/
theorem IsRerouting.prod [Fintype V] {S : V → Finset β} {C : V → Set (Finset β)}
    (hC : ∀ v, IsRerouting (S v) (C v)) : IsRerouting (glue S) (prodFamily S C) := by
  refine ⟨?_, fun X hX => hX.1, ?_, ?_⟩
  · choose X hX using fun v => (hC v).nonempty
    refine ⟨glue X, ?_, ?_⟩
    · intro x hx; rw [mem_glue] at hx ⊢; exact (hC x.1).subset _ (hX x.1) hx
    · intro v
      have : slice (glue X) v = X v := by ext b; simp
      rw [this]; exact hX v
  · rintro X ⟨h1, h2⟩
    refine ⟨Finset.sdiff_subset, fun v => ?_⟩
    have : slice (glue S \ X) v = S v \ slice X v := by ext b; simp
    rw [this]; exact (hC v).compl _ (h2 v)
  · rintro X ⟨h1, h2⟩
    let G : Word (V × β) → Prop := fun s => Local s ∧ (s.map Prod.fst).Nodup ∧
      (∀ p ∈ s.map Prod.fst, p ∈ X) ∧ ∀ v, Extendable (S v) (C v) (slice X v) (wslice s v)
    refine extendable_of_strategy G ?_ (fun s hs => ⟨hs.2.1, hs.2.2.1⟩) ?_ []
      ⟨by simp [Local], by simp, by simp, fun v => (hC v).ext _ (h2 v)⟩
    · intro s hs
      exact tame_prod (fun v => (hC v).subset) s hs.1 fun v => (hs.2.2.2 v).tame
    · rintro s ⟨hs1, hs2, hs3, hs4⟩ ⟨v, b⟩ hp hps
      cases hs4 v with
      | mk _ _ f hf h =>
        have hbs : b ∉ (wslice s v).map Prod.fst := by rw [mem_fst_wslice]; exact hps
        have hbX : b ∈ slice X v := mem_slice.2 hp
        obtain ⟨hq1, hq2⟩ := hf b hbX hbs
        refine ⟨(v, f b), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [Finset.mem_sdiff, mem_glue, mem_slice] at hq1 ⊢; exact hq1
        · rw [← mem_snd_wslice hs1]; exact hq2
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hs1 x hx
          · rfl
        · rw [List.map_append, List.nodup_append]
          refine ⟨hs2, by simp, ?_⟩
          rintro a ha c hc rfl
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
          subst hc; exact hps ha
        · intro p hp'
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hp'
          rcases hp' with hp' | rfl
          · exact hs3 p hp'
          · exact hp
        · intro w
          rw [wslice_append]
          by_cases hw : v = w
          · subst hw
            have : wslice [((v, b), (v, f b))] v = [(b, f b)] := by simp [wslice]
            rw [this]; exact h b hbX hbs
          · have : wslice [((v, b), (v, f b))] w = [] := by simp [wslice, hw]
            rw [this, List.append_nil]; exact hs4 w

/-- **Theorem 13 for gluings with several nodes.** Every relation `R v` on the ports `S v` contains a
rerouting system; the links join the port `a e` to the port `b e`. Then there is a colouring whose red
set at every node belongs to the relation and in which linked ports have different colours. -/
theorem gluing_colourable [Fintype V] (S : V → Finset β) (R : V → Set (Finset β))
    (hR : ∀ v, ∃ C ⊆ R v, IsRerouting (S v) C)
    {E : Type*} [Finite E] (a b : E → V × β) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ e e', a e ≠ b e') (haS : ∀ e, (a e).2 ∈ S (a e).1) (hbS : ∀ e, (b e).2 ∈ S (b e).1) :
    ∃ X : V → Finset β, (∀ v, X v ∈ R v) ∧ ∀ e, (a e).2 ∈ X (a e).1 ↔ (b e).2 ∉ X (b e).1 := by
  choose C hCR hC using hR
  obtain ⟨X, hX, h⟩ := (IsRerouting.prod hC).exists_proper a b ha hb hab
    (fun e => mem_glue.2 (haS e)) (fun e => mem_glue.2 (hbS e))
  exact ⟨slice X, fun v => hCR v (hX.2 v), fun e => by simpa using h e⟩

end

end Trailcore
