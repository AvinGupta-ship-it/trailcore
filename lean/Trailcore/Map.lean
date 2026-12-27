import Trailcore.Product

/-!
# Transport of rerouting systems and disjoint unions

Rerouting systems are transported along embeddings, and the union of two disjoint nodes on possibly
different port types is again a rerouting system.
-/

namespace Trailcore

variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

/-- The image of a family under an embedding of the ports. -/
def mapFamily (g : P ↪ Q) (C : Set (Finset P)) : Set (Finset Q) := {Y | ∃ X ∈ C, Y = X.map g}

/-- The image of a word. -/
def mapWord (g : P ↪ Q) (s : Word P) : Word Q := s.map (Prod.map g g)

omit [DecidableEq P] [DecidableEq Q] in
theorem fst_mapWord (g : P ↪ Q) (s : Word P) : (mapWord g s).map Prod.fst = (s.map Prod.fst).map g := by
  simp [mapWord, Function.comp_def]

omit [DecidableEq P] [DecidableEq Q] in
theorem snd_mapWord (g : P ↪ Q) (s : Word P) : (mapWord g s).map Prod.snd = (s.map Prod.snd).map g := by
  simp [mapWord, Function.comp_def]

theorem exch_map (g : P ↪ Q) (X : Finset P) (s : Word P) :
    exch (X.map g) (mapWord g s) = (exch X s).map g := by
  ext y
  simp only [exch, fst_mapWord, snd_mapWord, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset,
    Finset.mem_map, List.mem_map]
  constructor
  · rintro (⟨⟨x, hx, rfl⟩, h⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, .inl ⟨hx, fun ⟨z, hz, e⟩ => h ⟨x, ⟨z, hz, e⟩, rfl⟩⟩, rfl⟩
    · exact ⟨x, .inr hx, rfl⟩
  · rintro ⟨x, (⟨hx, h⟩ | hx), rfl⟩
    · exact .inl ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, e⟩ => h (g.injective e ▸ hz)⟩
    · exact .inr ⟨x, hx, rfl⟩

omit [DecidableEq P] [DecidableEq Q] in
theorem Shortcut.map (g : P ↪ Q) {s s' : Word P} (h : Shortcut s s') :
    Shortcut (mapWord g s) (mapWord g s') := by
  have aux : ∀ {s s' : Word P}, Jump s s' → Jump (mapWord g s) (mapWord g s') := by
    intro s s' h
    cases h with
    | mk u v t p q p' q' =>
      have := Jump.mk (mapWord g u) (mapWord g v) (mapWord g t) (g p) (g q) (g p') (g q')
      simpa [mapWord] using this
  induction h with
  | single h => exact .single (aux h)
  | tail _ h ih => exact .tail ih (aux h)

omit [DecidableEq P] [DecidableEq Q] in
theorem mapWord_split (g : P ↪ Q) {s : Word P} {u v : Word Q} {x : Q × Q}
    (h : mapWord g s = u ++ x :: v) :
    ∃ u' x' v', s = u' ++ x' :: v' ∧ u = mapWord g u' ∧ v = mapWord g v' := by
  unfold mapWord at h
  rw [List.map_eq_append_iff] at h
  obtain ⟨u', r, rfl, rfl, hr⟩ := h
  rw [List.map_eq_cons_iff] at hr
  obtain ⟨x', v', rfl, _, rfl⟩ := hr
  exact ⟨u', x', v', rfl, rfl, rfl⟩

theorem Tame.map (g : P ↪ Q) {C : Set (Finset P)} {X : Finset P} {s : Word P} (h : Tame C X s) :
    Tame (mapFamily g C) (X.map g) (mapWord g s) := by
  induction h with
  | good s _ h ih =>
    refine .good _ ?_ ⟨_, h, exch_map g X s⟩
    intro u x v e
    obtain ⟨u', x', v', rfl, rfl, rfl⟩ := mapWord_split g e
    have := ih u' x' v' rfl
    rwa [mapWord, List.map_append] at this
  | short s s' _ h1 _ ih ih' =>
    refine .short _ _ ?_ (h1.map g) ih'
    intro u x v e
    obtain ⟨u', x', v', rfl, rfl, rfl⟩ := mapWord_split g e
    have := ih u' x' v' rfl
    rwa [mapWord, List.map_append] at this

theorem Extendable.map (g : P ↪ Q) {S : Finset P} {C : Set (Finset P)} {X : Finset P} {s : Word P}
    (h : Extendable S C X s) : Extendable (S.map g) (mapFamily g C) (X.map g) (mapWord g s) := by
  classical
  induction h with
  | mk s ht f hf _ ih =>
    let f' : Q → Q := fun y => if h : ∃ x, g x = y then g (f h.choose) else y
    have hf' : ∀ x, f' (g x) = g (f x) := by
      intro x
      have h : ∃ x', g x' = g x := ⟨x, rfl⟩
      simp only [f', h, dite_true]
      rw [g.injective h.choose_spec]
    refine .mk _ (ht.map g) f' ?_ ?_
    · intro y hy hys
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      rw [fst_mapWord] at hys
      obtain ⟨h1, h2⟩ := hf x hx fun hm => hys (List.mem_map_of_mem hm)
      rw [hf', snd_mapWord, Finset.mem_sdiff, Finset.mem_map' g, Finset.mem_map' g]
      refine ⟨Finset.mem_sdiff.1 h1, fun hm => ?_⟩
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
      exact h2 (g.injective e ▸ hz)
    · intro y hy hys
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      rw [fst_mapWord] at hys
      have := ih x hx fun hm => hys (List.mem_map_of_mem hm)
      rw [hf']
      simpa [mapWord] using this

/-- Rerouting systems are transported along embeddings. -/
theorem IsRerouting.map (g : P ↪ Q) {S : Finset P} {C : Set (Finset P)} (hC : IsRerouting S C) :
    IsRerouting (S.map g) (mapFamily g C) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨X, hX⟩ := hC.nonempty; exact ⟨_, X, hX, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩; exact Finset.map_subset_map.2 (hC.subset X hX)
  · rintro _ ⟨X, hX, rfl⟩
    refine ⟨S \ X, hC.compl X hX, ?_⟩
    ext y; simp only [Finset.mem_sdiff, Finset.mem_map]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, h⟩; exact ⟨x, ⟨hx, fun h' => h ⟨x, h', rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, fun ⟨z, hz, e⟩ => h (g.injective e ▸ hz)⟩
  · rintro _ ⟨X, hX, rfl⟩; exact (hC.ext X hX).map g

/-- Two families of links between two disjoint systems. This is the form used for a bipartite graph:
`P` holds the ports of the left vertices and `Q` those of the right vertices. -/
theorem exists_proper_pair {S : Finset P} {C : Set (Finset P)} (hC : IsRerouting S C)
    {S' : Finset Q} {C' : Set (Finset Q)} (hC' : IsRerouting S' C')
    {E : Type*} [Finite E] (a : E → P) (b : E → Q) (ha : Function.Injective a)
    (hb : Function.Injective b) (haS : ∀ e, a e ∈ S) (hbS : ∀ e, b e ∈ S') :
    ∃ X ∈ C, ∃ Y ∈ C', ∀ e, a e ∈ X ↔ b e ∉ Y := by
  let S₂ : Bool → Finset (P ⊕ Q) := fun v => bif v then S'.map .inr else S.map .inl
  let C₂ : Bool → Set (Finset (P ⊕ Q)) := fun v => bif v then mapFamily .inr C' else mapFamily .inl C
  obtain ⟨X, hX, h⟩ := gluing_colourable S₂ C₂
    (fun v => ⟨C₂ v, subset_rfl, by cases v; exacts [hC.map _, hC'.map _]⟩)
    (fun e => (false, .inl (a e))) (fun e => (true, .inr (b e)))
    (fun e e' h => ha (by simpa using h)) (fun e e' h => hb (by simpa using h)) (by simp)
    (fun e => by simpa [S₂] using haS e) (fun e => by simpa [S₂] using hbS e)
  obtain ⟨X₁, h1, e1⟩ := hX false
  obtain ⟨Y₁, h2, e2⟩ := hX true
  refine ⟨X₁, h1, Y₁, h2, fun e => ?_⟩
  have := h e
  rw [e1, e2] at this
  simpa using this

end Trailcore
