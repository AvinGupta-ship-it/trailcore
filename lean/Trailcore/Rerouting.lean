import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Rerouting systems

Words, shortcuts, tame and extendable words, rerouting systems (Definition 13.1), and the
rerouting theorem (Theorem 13).

A gluing is represented by one ground set `S` of ports together with a family `C` of subsets of `S`.
The gluing of several nodes is the product family (`Trailcore.Product`), and links are given by two
injective maps `a b : E → P` with disjoint ranges.
-/

namespace Trailcore

variable {P : Type*}

/-- A word is a sequence of passes `(p, q)`: enter at `p`, leave at `q`. -/
abbrev Word (P : Type*) := List (P × P)

/-- One jump: at the pass `(p, q)` leave by the later exit `q'` instead, and drop what lies between. -/
inductive Jump : Word P → Word P → Prop
  | mk (u v t : Word P) (p q p' q' : P) :
      Jump (u ++ (p, q) :: (v ++ (p', q') :: t)) (u ++ (p, q') :: t)

/-- A shortcut is a composition of one or more jumps. -/
def Shortcut : Word P → Word P → Prop := Relation.TransGen Jump

section
variable [DecidableEq P]

/-- The result `X · s` of exchanging the entries of `s` for its exits. -/
def exch (X : Finset P) (s : Word P) : Finset P :=
  (X \ (s.map Prod.fst).toFinset) ∪ (s.map Prod.snd).toFinset

/-- Tame words: every word obtained by deleting a pass is tame, and either the exchange stays in the
family or some shortcut is tame. -/
inductive Tame (C : Set (Finset P)) (X : Finset P) : Word P → Prop
  | good (s : Word P) (hdel : ∀ u x v, s = u ++ x :: v → Tame C X (u ++ v))
      (h : exch X s ∈ C) : Tame C X s
  | short (s s' : Word P) (hdel : ∀ u x v, s = u ++ x :: v → Tame C X (u ++ v))
      (hs : Shortcut s s') (h : Tame C X s') : Tame C X s

/-- Extendable words: tame, and every further entry has an exit after which the word is extendable. -/
inductive Extendable (S : Finset P) (C : Set (Finset P)) (X : Finset P) : Word P → Prop
  | mk (s : Word P) (ht : Tame C X s) (f : P → P)
      (hf : ∀ p ∈ X, p ∉ s.map Prod.fst → f p ∈ S \ X ∧ f p ∉ s.map Prod.snd)
      (h : ∀ p ∈ X, p ∉ s.map Prod.fst → Extendable S C X (s ++ [(p, f p)])) :
      Extendable S C X s

/-- Rerouting systems on the ground set `S`. -/
structure IsRerouting (S : Finset P) (C : Set (Finset P)) : Prop where
  nonempty : C.Nonempty
  subset : ∀ X ∈ C, X ⊆ S
  compl : ∀ X ∈ C, S \ X ∈ C
  ext : ∀ X ∈ C, Extendable S C X []

theorem Extendable.tame {S : Finset P} {C : Set (Finset P)} {X : Finset P} {s : Word P}
    (h : Extendable S C X s) : Tame C X s := by
  cases h with
  | mk _ ht _ _ _ => exact ht

end

/-! ### Trails -/

/-- A trail with respect to a link relation: from the entry `x` to the exit `g`. -/
inductive Trail (Lk : P → P → Prop) : P → Word P → P → Prop
  | single (p q : P) : Trail Lk p [(p, q)] q
  | cons (p q p' : P) (s : Word P) (g : P) (h : Lk q p') (t : Trail Lk p' s g) :
      Trail Lk p ((p, q) :: s) g

namespace Trail

variable {Lk : P → P → Prop}

theorem snoc {x g : P} {s : Word P} (h : Trail Lk x s g) {p : P} (hl : Lk g p) (q : P) :
    Trail Lk x (s ++ [(p, q)]) q := by
  induction h with
  | single p₀ q₀ => exact .cons _ _ _ _ _ hl (.single _ _)
  | cons p₀ q₀ p' s g h _ ih => exact .cons _ _ _ _ _ h (ih hl)

theorem tail_of_append {g p' q' : P} {t : Word P} (v : Word P) :
    ∀ {x : P}, Trail Lk x (v ++ (p', q') :: t) g →
      (t = [] ∧ q' = g) ∨ ∃ p'', Lk q' p'' ∧ Trail Lk p'' t g := by
  induction v with
  | nil =>
    intro x h
    cases h with
    | single => exact .inl ⟨rfl, rfl⟩
    | cons _ _ p'' _ _ h t => exact .inr ⟨p'', h, t⟩
  | cons y v ih =>
    intro x h
    obtain ⟨y1, y2⟩ := y
    simp only [List.cons_append] at h
    generalize hl : v ++ (p', q') :: t = l at h
    cases h with
    | single => simp at hl
    | cons _ _ p₁ _ _ h t' => subst hl; exact ih t'

theorem jump {x g : P} {s s' : Word P} (h : Trail Lk x s g) (hj : Jump s s') : Trail Lk x s' g := by
  cases hj with
  | mk u v t p q p' q' =>
    induction u generalizing x with
    | nil =>
      have hx : p = x := by
        simp only [List.nil_append] at h
        generalize (v ++ (p', q') :: t) = l at h
        cases h <;> rfl
      subst hx
      have := tail_of_append (x := p) ((p, q) :: v) (by simpa using h)
      rcases this with ⟨rfl, rfl⟩ | ⟨p'', hl, ht⟩
      · exact .single _ _
      · exact .cons _ _ _ _ _ hl ht
    | cons y u ih =>
      obtain ⟨y1, y2⟩ := y
      simp only [List.cons_append] at h ⊢
      generalize hl : u ++ (p, q) :: (v ++ (p', q') :: t) = l at h
      cases h with
      | single => simp at hl
      | cons _ _ p₁ _ _ h t' => subst hl; exact .cons _ _ _ _ _ h (ih t')

theorem shortcut {x g : P} {s s' : Word P} (h : Trail Lk x s g) (hj : Shortcut s s') :
    Trail Lk x s' g := by
  induction hj with
  | single hj => exact h.jump hj
  | tail _ hj ih => exact ih.jump hj

theorem start_mem {x g : P} {s : Word P} (h : Trail Lk x s g) : x ∈ s.map Prod.fst := by
  cases h <;> simp

/-- Every entry is the start or is linked to an earlier exit. -/
theorem fst_mem {x g : P} {s : Word P} (h : Trail Lk x s g) :
    ∀ p ∈ s.map Prod.fst, p = x ∨ ∃ q ∈ s.map Prod.snd, Lk q p := by
  induction h with
  | single => simp
  | cons p q p' s g hl t ih =>
    intro r hr
    simp only [List.map_cons, List.mem_cons] at hr ⊢
    rcases hr with rfl | hr
    · exact .inl rfl
    · rcases ih r hr with rfl | ⟨q', hq', hl'⟩
      · exact .inr ⟨q, .inl rfl, hl⟩
      · exact .inr ⟨q', .inr hq', hl'⟩

/-- Every exit is the end or is linked to a later entry. -/
theorem snd_mem {x g : P} {s : Word P} (h : Trail Lk x s g) :
    ∀ q ∈ s.map Prod.snd, q = g ∨ ∃ p ∈ s.map Prod.fst, Lk q p := by
  induction h with
  | single => simp
  | cons p q p' s g hl t ih =>
    intro r hr
    simp only [List.map_cons, List.mem_cons] at hr ⊢
    rcases hr with rfl | hr
    · exact .inr ⟨p', .inr t.start_mem, hl⟩
    · rcases ih r hr with rfl | ⟨q', hq', hl'⟩
      · exact .inl rfl
      · exact .inr ⟨q', .inr hq', hl'⟩

end Trail

theorem Jump.snd_subset {s s' : Word P} (h : Jump s s') :
    s'.map Prod.snd ⊆ s.map Prod.snd := by
  cases h; intro x; simp; tauto

theorem Shortcut.snd_subset {s s' : Word P} (h : Shortcut s s') :
    s'.map Prod.snd ⊆ s.map Prod.snd := by
  induction h with
  | single h => exact h.snd_subset
  | tail _ h ih => exact h.snd_subset.trans ih

section
variable [DecidableEq P]

theorem Tame.exists_good {C : Set (Finset P)} {X : Finset P} {Lk : P → P → Prop} {s : Word P}
    (h : Tame C X s) {x g : P} (ht : Trail Lk x s g) :
    ∃ s', exch X s' ∈ C ∧ Trail Lk x s' g ∧ s'.map Prod.snd ⊆ s.map Prod.snd := by
  induction h with
  | good s _ h _ => exact ⟨s, h, ht, fun _ h => h⟩
  | short s s' _ hs _ _ ih =>
    obtain ⟨s'', h1, h2, h3⟩ := ih (ht.shortcut hs)
    exact ⟨s'', h1, h2, h3.trans hs.snd_subset⟩

/-- Building a trail: an extendable word can be continued until it stops at an unlinked exit. -/
theorem Extendable.exists_trail {S : Finset P} {C : Set (Finset P)} {X : Finset P}
    {Lk : P → P → Prop} {x : P}
    (hX : ∀ q p, Lk q p → q ∈ S \ X → p ∈ X)
    (hinj : ∀ q q' p, Lk q p → Lk q' p → q = q')
    (hx : ∀ q, ¬ Lk q x) {s : Word P} (h : Extendable S C X s) :
    ∀ p ∈ X, ((s = [] ∧ p = x) ∨ ∃ g, Trail Lk x s g ∧ Lk g p) → p ∉ s.map Prod.fst →
      (∀ q ∈ s.map Prod.snd, q ∈ S \ X) →
      ∃ s' g, Tame C X s' ∧ Trail Lk x s' g ∧ (∀ p, ¬ Lk g p) ∧
        ∀ q ∈ s'.map Prod.snd, q ∈ S \ X := by
  induction h with
  | mk s _ f hf h ih =>
    intro p hp hs hps hsnd
    obtain ⟨hfS, hfn⟩ := hf p hp hps
    have ht : Trail Lk x (s ++ [(p, f p)]) (f p) := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨g, hg, hl⟩
      · exact .single _ _
      · exact hg.snoc hl _
    have hsnd' : ∀ q ∈ (s ++ [(p, f p)]).map Prod.snd, q ∈ S \ X := by
      intro q hq
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hsnd q hq
      · exact hfS
    by_cases hu : ∃ p', Lk (f p) p'
    · obtain ⟨p', hl⟩ := hu
      refine ih p hp hps p' (hX _ _ hl hfS) (.inr ⟨_, ht, hl⟩) ?_ hsnd'
      intro hmem
      have hne : p' ≠ x := fun e => hx _ (e ▸ hl)
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton] at hmem
      have key : (∃ g, Trail Lk x s g ∧ p' ∈ s.map Prod.fst) ∨ ∃ g, Trail Lk x s g ∧ Lk g p' := by
        rcases hmem with hm | rfl
        · rcases hs with ⟨rfl, _⟩ | ⟨g, hg, _⟩
          · simp at hm
          · exact .inl ⟨g, hg, hm⟩
        · rcases hs with ⟨_, rfl⟩ | ⟨g, hg, hl'⟩
          · exact absurd rfl hne
          · exact .inr ⟨g, hg, hl'⟩
      rcases key with ⟨g, hg, hm⟩ | ⟨g, hg, hl'⟩
      · rcases hg.fst_mem p' hm with e | ⟨q, hq, hl'⟩
        · exact hne e
        · exact hfn (hinj _ _ _ hl hl' ▸ hq)
      · have : g ∈ s.map Prod.snd := by
          clear * - hg
          induction hg with
          | single => simp
          | cons _ _ _ _ _ _ _ ih => simp only [List.map_cons, List.mem_cons]; exact .inr ih
        exact hfn (hinj _ _ _ hl hl' ▸ this)
    · exact ⟨_, _, (h p hp hps).tame, ht, fun p' h' => hu ⟨p', h'⟩, hsnd'⟩

/-- **Rerouting theorem** (Theorem 13). If `C` is a rerouting system on `S` and the links are given by
injective maps `a, b` into `S` with disjoint ranges, some member of `C` contains exactly one port of
every link. -/
theorem IsRerouting.exists_proper {S : Finset P} {C : Set (Finset P)} (hC : IsRerouting S C)
    {E : Type*} [Finite E] (a b : E → P) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ e e', a e ≠ b e') (haS : ∀ e, a e ∈ S) (hbS : ∀ e, b e ∈ S) :
    ∃ X ∈ C, ∀ e, a e ∈ X ↔ b e ∉ X := by
  classical
  have := Fintype.ofFinite E
  suffices H : ∀ F : Finset E, ∃ X ∈ C, ∀ e ∈ F, (a e ∈ X ↔ b e ∉ X) by
    obtain ⟨X, hX, h⟩ := H Finset.univ
    exact ⟨X, hX, fun e => h e (Finset.mem_univ _)⟩
  intro F
  induction F using Finset.induction_on with
  | empty => obtain ⟨X, hX⟩ := hC.nonempty; exact ⟨X, hX, by simp⟩
  | insert f F hf ih =>
    obtain ⟨X₀, hX₀, h₀⟩ := ih
    by_cases hdone : a f ∈ X₀ ↔ b f ∉ X₀
    · exact ⟨X₀, hX₀, by simpa [hdone] using h₀⟩
    -- after a global exchange of colours both free ports are red
    obtain ⟨X, hX, h, haf, hbf⟩ : ∃ X ∈ C, (∀ e ∈ F, (a e ∈ X ↔ b e ∉ X)) ∧ a f ∈ X ∧ b f ∈ X := by
      by_cases h1 : a f ∈ X₀
      · exact ⟨X₀, hX₀, h₀, h1, by tauto⟩
      · refine ⟨S \ X₀, hC.compl _ hX₀, fun e he => ?_, ?_, ?_⟩
        · have := h₀ e he
          simp only [Finset.mem_sdiff, haS e, hbS e, true_and]; tauto
        · simp [haS f, h1]
        · simp only [Finset.mem_sdiff, hbS f, true_and]; tauto
    have hXS := hC.subset X hX
    let Lk : P → P → Prop := fun q p => ∃ e ∈ F, (q = a e ∧ p = b e) ∨ (q = b e ∧ p = a e)
    have hinj : ∀ q q' p, Lk q p → Lk q' p → q = q' := by
      rintro q q' p ⟨e, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ ⟨e', _, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · rw [hb h2]
      · exact absurd h2.symm (hab _ _)
      · exact absurd h2 (hab _ _)
      · rw [ha h2]
    have hsymm : ∀ q p, Lk q p → Lk p q := by
      rintro q p ⟨e, he, h | h⟩
      · exact ⟨e, he, .inr ⟨h.2, h.1⟩⟩
      · exact ⟨e, he, .inl ⟨h.2, h.1⟩⟩
    have hafree : ∀ q, ¬ Lk q (a f) := by
      rintro q ⟨e, he, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact hab _ _ h2
      · exact hf (ha h2 ▸ he)
    have hbfree : ∀ q, ¬ Lk q (b f) := by
      rintro q ⟨e, he, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact hf (hb h2 ▸ he)
      · exact hab _ _ h2.symm
    have hred : ∀ q p, Lk q p → q ∈ S \ X → p ∈ X := by
      rintro q p ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ hq
      · have := h e he; have := (Finset.mem_sdiff.1 hq).2; tauto
      · have := h e he; have := (Finset.mem_sdiff.1 hq).2; tauto
    obtain ⟨s₁, g, ht₁, htr₁, hg, hsnd₁⟩ :=
      (hC.ext X hX).exists_trail hred hinj hafree (a f) haf (.inl ⟨rfl, rfl⟩) (by simp) (by simp)
    obtain ⟨s, hsC, htr, hsub⟩ := ht₁.exists_good htr₁
    have hsnd : ∀ q ∈ s.map Prod.snd, q ∈ S \ X := fun q hq => hsnd₁ q (hsub hq)
    have mem_red : ∀ p ∈ X, (p ∈ exch X s ↔ p ∉ s.map Prod.fst) := by
      intro p hp
      have : p ∉ s.map Prod.snd := fun hq => (Finset.mem_sdiff.1 (hsnd p hq)).2 hp
      simp only [exch, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]; tauto
    have mem_blue : ∀ q, q ∉ X → (q ∈ exch X s ↔ q ∈ s.map Prod.snd) := by
      intro q hq
      simp only [exch, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]; tauto
    have hlink : ∀ q p, Lk q p → q ∉ X → p ∈ X → (q ∈ s.map Prod.snd ↔ p ∈ s.map Prod.fst) := by
      intro q p hl _ _
      constructor
      · intro hq
        rcases htr.snd_mem q hq with rfl | ⟨p', hp', hl'⟩
        · exact absurd hl (hg p)
        · exact hinj _ _ _ (hsymm _ _ hl) (hsymm _ _ hl') ▸ hp'
      · intro hp
        rcases htr.fst_mem p hp with rfl | ⟨q', hq', hl'⟩
        · exact absurd hl (hafree q)
        · exact hinj _ _ _ hl hl' ▸ hq'
    refine ⟨exch X s, hsC, fun e he => ?_⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · have h1 : a e ∉ exch X s := by rw [mem_red _ haf]; exact not_not.2 htr.start_mem
      have h2 : b e ∈ exch X s := by
        rw [mem_red _ hbf]
        intro hm
        rcases htr.fst_mem _ hm with e1 | ⟨q, _, hl⟩
        · exact hab _ _ e1.symm
        · exact hbfree q hl
      tauto
    · have hc := h e he
      by_cases h1 : a e ∈ X
      · have h2 : b e ∉ X := hc.1 h1
        have := hlink (b e) (a e) ⟨e, he, .inr ⟨rfl, rfl⟩⟩ h2 h1
        rw [mem_red _ h1, mem_blue _ h2]; tauto
      · have h2 : b e ∈ X := by tauto
        have := hlink (a e) (b e) ⟨e, he, .inl ⟨rfl, rfl⟩⟩ h1 h2
        rw [mem_blue _ h1, mem_red _ h2]; tauto

end

end Trailcore
