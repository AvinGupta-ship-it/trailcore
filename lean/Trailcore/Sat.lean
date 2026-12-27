import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-!
# A checker for propositional refutations

Clauses are pairs of bit masks: the variables that occur positively and those that occur negatively. A
refutation is a numbered list of clauses. The first ones are axioms, produced by a function from short
descriptions; every other clause follows from earlier ones by unit propagation, and the last one is empty.
`refutation_sound` says that the axioms used in an accepted refutation have no common model.

The checker is evaluated by the kernel of Lean. No compiled code and no axiom beyond the standard ones is
involved. The command `refutation` reads the data from a text file; it is not trusted, since the kernel
checks everything that is proved from the data. The functions are written with recursors because the kernel
evaluates these much faster than definitions by pattern matching.
-/

namespace Trailcore.Sat

/-- A clause holds under an assignment: `p` contains the positive and `n` the negative variables. -/
def Holds (v : ℕ → Prop) (p n : ℕ) : Prop :=
  (∃ i, p.testBit i = true ∧ v i) ∨ ∃ i, n.testBit i = true ∧ ¬ v i

/-- Numbered clauses in a search tree. Numbers below `m` are found on the left of a node. -/
inductive Tree
  | leaf (p n : ℕ)
  | node (m : ℕ) (l r : Tree)

/-- Pass the clause with number `k` to `f`. -/
noncomputable def Tree.get {α : Type} (t : Tree) : ℕ → (ℕ → ℕ → α) → α :=
  Tree.rec (motive := fun _ => ℕ → (ℕ → ℕ → α) → α) (fun p n _ f => f p n)
    (fun m _ _ gl gr k f => Bool.rec (gl k f) (gr k f) (m.ble k)) t

/-- The positive and negative parts of the clause with number `k`. -/
noncomputable def Tree.pos (t : Tree) (k : ℕ) : ℕ := t.get k fun p _ => p
@[inherit_doc Tree.pos] noncomputable def Tree.neg (t : Tree) (k : ℕ) : ℕ := t.get k fun _ n => n

theorem Tree.get_eq {α : Type} (f : ℕ → ℕ → α) : ∀ (t : Tree) (k : ℕ), t.get k f = f (t.pos k) (t.neg k)
  | leaf _ _, _ => rfl
  | node m l r, k => by
    change Bool.rec (l.get k f) (r.get k f) (m.ble k) = f (Bool.rec (l.pos k) (r.pos k) (m.ble k))
      (Bool.rec (l.neg k) (r.neg k) (m.ble k))
    cases m.ble k
    · exact l.get_eq f k
    · exact r.get_eq f k

/-- Evaluate the number `x` before it is passed to `f`. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (n + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- Unit propagation with the listed clauses, all of them with numbers below `k`, from the variables `T`
assumed true and `F` assumed false. -/
noncomputable def propagate (t : Tree) (k : ℕ) (hs : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun h _ rest T F => Bool.rec (t.get h fun p n =>
        force (p ^^^ (p &&& F)) fun a => force (n ^^^ (n &&& T)) fun b =>
          Bool.rec
            (Bool.rec false
              (Bool.rec false (force (T ||| a) fun T' => rest T' F) ((a &&& (a - 1)).beq 0)) (b.beq 0))
            (Bool.rec
              (Bool.rec false (force (F ||| b) fun F' => rest T F') ((b &&& (b - 1)).beq 0)) true (b.beq 0))
            (a.beq 0))
      false (k.ble h)) hs

theorem testBit_diff (p F i : ℕ) : (p ^^^ (p &&& F)).testBit i = (p.testBit i && !(F.testBit i)) := by
  rw [Nat.testBit_xor, Nat.testBit_and]; cases p.testBit i <;> cases F.testBit i <;> rfl

theorem eq_of_testBit_two {a i j : ℕ} (h : a &&& (a - 1) = 0) (hi : a.testBit i = true) (hj : a.testBit j = true) :
    i = j := by
  have h0 : a ≠ 0 := by rintro rfl; simp at hi
  obtain ⟨k, hk⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).1 h
  subst hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
  omega

theorem propagate_sound {t : Tree} {k : ℕ} {v : ℕ → Prop} (ht : ∀ j < k, Holds v (t.pos j) (t.neg j)) :
    ∀ (hs : List ℕ) (T F : ℕ), propagate t k hs T F = true → (∀ i, T.testBit i = true → v i) →
      (∀ i, F.testBit i = true → ¬ v i) → False
  | [], _, _, h, _, _ => by cases h
  | h :: hs, T, F, hp, hT, hF => by
    change Bool.rec (t.get h fun p n =>
        force (p ^^^ (p &&& F)) fun a => force (n ^^^ (n &&& T)) fun b =>
          Bool.rec
            (Bool.rec false (Bool.rec false (force (T ||| a) fun T' => propagate t k hs T' F)
              ((a &&& (a - 1)).beq 0)) (b.beq 0))
            (Bool.rec (Bool.rec false (force (F ||| b) fun F' => propagate t k hs T F')
              ((b &&& (b - 1)).beq 0)) true (b.beq 0)) (a.beq 0)) false (k.ble h) = true at hp
    cases hk : k.ble h <;> rw [hk] at hp <;> dsimp only at hp
    swap
    · cases hp
    have hkh : h < k := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (not_lt.1 hc)] at hk; cases hk
    have hc := ht h hkh
    rw [Tree.get_eq] at hp
    generalize t.pos h = p at hc hp
    generalize t.neg h = n at hc hp
    simp only [force_eq] at hp
    -- the literals that are not yet false
    have h1 : (∃ i, (p ^^^ (p &&& F)).testBit i = true ∧ v i) ∨
        ∃ i, (n ^^^ (n &&& T)).testBit i = true ∧ ¬ v i := by
      rcases hc with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
      · refine .inl ⟨i, ?_, hv⟩
        have : F.testBit i = false := by
          cases hFi : F.testBit i
          · rfl
          · exact absurd hv (hF i hFi)
        rw [testBit_diff, hi, this]; rfl
      · refine .inr ⟨i, ?_, hv⟩
        have : T.testBit i = false := by
          cases hTi : T.testBit i
          · rfl
          · exact absurd (hT i hTi) hv
        rw [testBit_diff, hi, this]; rfl
    generalize p ^^^ (p &&& F) = a at hp h1
    generalize n ^^^ (n &&& T) = b at hp h1
    have zero : ∀ {x : ℕ}, x.beq 0 = true → x = 0 := fun h => Nat.eq_of_beq_eq_true h
    cases ha : a.beq 0 <;> cases hb : b.beq 0 <;> rw [ha, hb] at hp <;> dsimp only at hp
    · cases hp
    · -- one positive literal is left
      obtain rfl := zero hb
      cases h2 : (a &&& (a - 1)).beq 0 <;> rw [h2] at hp <;> dsimp only at hp
      · cases hp
      · obtain ⟨i, hi, hv⟩ : ∃ i, a.testBit i = true ∧ v i := by
          rcases h1 with h1 | ⟨i, hi, _⟩
          · exact h1
          · simp at hi
        refine propagate_sound ht hs _ _ hp (fun j hj => ?_) hF
        rw [Nat.testBit_or, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · exact hT j hj
        · rw [← eq_of_testBit_two (zero h2) hi hj]; exact hv
    · obtain rfl := zero ha
      cases h2 : (b &&& (b - 1)).beq 0 <;> rw [h2] at hp <;> dsimp only at hp
      · cases hp
      · obtain ⟨i, hi, hv⟩ : ∃ i, b.testBit i = true ∧ ¬ v i := by
          rcases h1 with ⟨i, hi, _⟩ | h1
          · simp at hi
          · exact h1
        refine propagate_sound ht hs _ _ hp hT (fun j hj => ?_)
        rw [Nat.testBit_or, Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · exact hF j hj
        · rw [← eq_of_testBit_two (zero h2) hi hj]; exact hv
    · obtain rfl := zero ha
      obtain rfl := zero hb
      rcases h1 with ⟨i, hi, _⟩ | ⟨i, hi, _⟩ <;> simp at hi

/-- The clauses with numbers from `k` on are those given by the listed descriptions. The test `ok` checks
side conditions of a description, `gen` computes the clause. -/
noncomputable def axiomsOk {G : Type} (ok : G → Bool) (gen : G → (ℕ → ℕ → Bool) → Bool) (t : Tree) (gs : List G) :
    ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun g _ rest k => Bool.rec false
      (Bool.rec false (force (k + 1) fun k' => rest k')
        (t.get k fun p n => gen g fun p' n' => Bool.rec false (n'.beq n) (p'.beq p))) (ok g)) gs

/-- The clauses with numbers from `k` on follow from earlier ones by propagation with the listed hints, up
to an empty clause. -/
noncomputable def stepsOk (t : Tree) (hints : List (List ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun hs _ rest k => t.get k fun p n =>
      Bool.rec false (Bool.rec (force (k + 1) fun k' => rest k') true ((p ||| n).beq 0)) (propagate t k hs n p)) hints

/-- The clauses with numbers from `k` to `k'` follow from earlier ones. -/
noncomputable def segmentOk (t : Tree) (hints : List (List ℕ)) (k' : ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun k => k.beq k')
    (fun hs _ rest k => t.get k fun p n =>
      Bool.rec false (force (k + 1) fun k' => rest k') (propagate t k hs n p)) hints

/-- No assignment satisfies the clauses with numbers below `k`. -/
def Refuted (t : Tree) (k : ℕ) : Prop := ∀ v : ℕ → Prop, ¬ ∀ j < k, Holds v (t.pos j) (t.neg j)

/-- `gen g` passes a clause to its argument. The clause holds under `v`. -/
def GenHolds (v : ℕ → Prop) (gen : (ℕ → ℕ → Bool) → Bool) : Prop := ∃ p n, (∀ f, gen f = f p n) ∧ Holds v p n

theorem axiomsOk_sound {G : Type} {ok : G → Bool} {gen : G → (ℕ → ℕ → Bool) → Bool} {t : Tree} {v : ℕ → Prop}
    (hv : ∀ g, ok g = true → GenHolds v (gen g)) : ∀ (gs : List G) (k : ℕ),
    axiomsOk ok gen t gs k = true → ∀ j, k ≤ j → j < k + gs.length → Holds v (t.pos j) (t.neg j)
  | [], k, _, j, h1, h2 => by simp at h2; omega
  | g :: gs, k, h, j, h1, h2 => by
    change Bool.rec false (Bool.rec false (force (k + 1) fun k' => axiomsOk ok gen t gs k')
        (t.get k fun p n => gen g fun p' n' => Bool.rec false (n'.beq n) (p'.beq p))) (ok g) = true at h
    cases h3 : ok g <;> rw [h3] at h <;> dsimp only at h
    · cases h
    obtain ⟨p, n, hg, hc⟩ := hv g h3
    rw [Tree.get_eq, hg, force_eq] at h
    cases h4 : p.beq (t.pos k) <;> rw [h4] at h <;> dsimp only at h
    · cases h
    cases h5 : n.beq (t.neg k) <;> rw [h5] at h <;> dsimp only at h
    · cases h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h6
    · rw [← Nat.eq_of_beq_eq_true h4, ← Nat.eq_of_beq_eq_true h5]; exact hc
    · exact axiomsOk_sound hv gs (k + 1) h j h6 (by simp only [List.length_cons] at h2; omega)

/-- The test can be carried out for parts of a list. -/
theorem axiomsOk_append {G : Type} {ok : G → Bool} {gen : G → (ℕ → ℕ → Bool) → Bool} {t : Tree} {l' : List G} :
    ∀ {l : List G} {k : ℕ}, axiomsOk ok gen t l k = true → axiomsOk ok gen t l' (k + l.length) = true →
      axiomsOk ok gen t (l ++ l') k = true
  | [], k, _, h => h
  | g :: l, k, h, h' => by
    change Bool.rec false (Bool.rec false (force (k + 1) fun k' => axiomsOk ok gen t l k')
        (t.get k fun p n => gen g fun p' n' => Bool.rec false (n'.beq n) (p'.beq p))) (ok g) = true at h
    change Bool.rec false (Bool.rec false (force (k + 1) fun k' => axiomsOk ok gen t (l ++ l') k')
        (t.get k fun p n => gen g fun p' n' => Bool.rec false (n'.beq n) (p'.beq p))) (ok g) = true
    cases h3 : ok g <;> rw [h3] at h <;> dsimp only at h ⊢
    · cases h
    cases h4 : (t.get k fun p n => gen g fun p' n' => Bool.rec false (n'.beq n) (p'.beq p)) <;> rw [h4] at h <;>
      dsimp only at h ⊢
    · cases h
    rw [force_eq] at h ⊢
    exact axiomsOk_append h (by rwa [show k + 1 + l.length = k + (g :: l).length by simp only [List.length_cons]; omega])

theorem stepsOk_sound {t : Tree} {v : ℕ → Prop} : ∀ (hints : List (List ℕ)) (k : ℕ),
    (∀ j < k, Holds v (t.pos j) (t.neg j)) → stepsOk t hints k = true → False
  | [], _, _, h => by cases h
  | hs :: rest, k, ht, h => by
    change (t.get k fun p n => Bool.rec false (Bool.rec (force (k + 1) fun k' => stepsOk t rest k') true
      ((p ||| n).beq 0)) (propagate t k hs n p)) = true at h
    rw [Tree.get_eq, force_eq] at h
    cases h1 : propagate t k hs (t.neg k) (t.pos k) <;> rw [h1] at h <;> dsimp only at h
    · cases h
    have hc : Holds v (t.pos k) (t.neg k) := by
      by_contra hc
      unfold Holds at hc
      push Not at hc
      exact propagate_sound ht hs _ _ h1 (fun i hi => hc.2 i hi) (fun i hi => hc.1 i hi)
    cases h2 : (t.pos k ||| t.neg k).beq 0 <;> rw [h2] at h <;> dsimp only at h
    · refine stepsOk_sound (v := v) rest (k + 1) (fun j hj => ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ht j hj
      · exact hc
    · have h3 := Nat.eq_of_beq_eq_true h2
      have h4 : t.pos k = 0 := by
        have := Nat.left_le_or (n := t.pos k) (m := t.neg k); omega
      have h5 : t.neg k = 0 := by
        have := Nat.right_le_or (n := t.pos k) (m := t.neg k); omega
      rw [h4, h5] at hc
      rcases hc with ⟨i, hi, _⟩ | ⟨i, hi, _⟩ <;> simp at hi

theorem segmentOk_sound {t : Tree} {v : ℕ → Prop} {k' : ℕ} : ∀ (hints : List (List ℕ)) (k : ℕ),
    (∀ j < k, Holds v (t.pos j) (t.neg j)) → segmentOk t hints k' k = true →
      ∀ j < k', Holds v (t.pos j) (t.neg j)
  | [], k, ht, h => by
    have : k = k' := Nat.eq_of_beq_eq_true h
    rw [← this]; exact ht
  | hs :: rest, k, ht, h => by
    change (t.get k fun p n => Bool.rec false (force (k + 1) fun k => segmentOk t rest k' k)
      (propagate t k hs n p)) = true at h
    rw [Tree.get_eq, force_eq] at h
    cases h1 : propagate t k hs (t.neg k) (t.pos k) <;> rw [h1] at h <;> dsimp only at h
    · cases h
    refine segmentOk_sound rest (k + 1) (fun j hj => ?_) h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ht j hj
    · by_contra hc
      unfold Holds at hc
      push Not at hc
      exact propagate_sound ht hs _ _ h1 (fun i hi => hc.2 i hi) (fun i hi => hc.1 i hi)

theorem refuted_of_segment {t : Tree} {k k' : ℕ} (hints : List (List ℕ)) (h : segmentOk t hints k' k = true)
    (h' : Refuted t k') : Refuted t k := fun v hv => h' v (segmentOk_sound hints k hv h)

theorem refuted_of_steps {t : Tree} {k : ℕ} (hints : List (List ℕ)) (h : stepsOk t hints k = true) :
    Refuted t k := fun _ hv => stepsOk_sound hints k hv h

/-- **Soundness.** If the axioms of a refuted list of clauses are produced from valid descriptions, no
assignment satisfies all clauses with valid descriptions. -/
theorem refutation_sound {G : Type} {ok : G → Bool} {gen : G → (ℕ → ℕ → Bool) → Bool} {t : Tree}
    {gs : List G} {k : ℕ} (h' : Refuted t k) (hk : gs.length = k) (h : axiomsOk ok gen t gs 0 = true)
    (v : ℕ → Prop) (hv : ∀ g, ok g = true → GenHolds v (gen g)) : False :=
  h' v fun j hj => axiomsOk_sound hv gs 0 h j (Nat.zero_le _) (by omega)

/-! ### Reading the data -/

open Lean Elab Command Meta

private def parseNat (s : String) : ℕ := s.foldl (init := 0) fun a c =>
  a * 32 + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)

private def listE (type : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [Level.zero]) type x l) (mkApp (mkConst ``List.nil [Level.zero]) type)

private partial def treeE (a : Array (ℕ × ℕ)) (lo hi : ℕ) : Expr :=
  if hi ≤ lo + 1 then
    let (p, n) := a.getD lo (1, 1)
    mkApp2 (mkConst ``Tree.leaf) (mkRawNatLit p) (mkRawNatLit n)
  else
    let m := (lo + hi) / 2
    mkApp3 (mkConst ``Tree.node) (mkRawNatLit m) (treeE a lo m) (treeE a m hi)

/-- `load_refutation name "file"` reads a refutation from a text file next to the source. It defines
`name.tree`, `name.gens`, the list of descriptions, and `name.hints₀, …`, and proves `name.refuted`, which
says that the clauses with numbers below the number of descriptions are refuted. The kernel evaluates
`segmentOk` for every part of the list of hints.

Numbers are written in base 32. The first line holds the number of axioms and the number of clauses; then
follow one line for each axiom with its description, one line for each clause with its two masks, and one
line for each step with its hints. -/
elab "load_refutation " name:ident file:str : command => do
  let src : System.FilePath := (← getFileName)
  let dir := src.parent.getD "."
  let text ← IO.FS.readFile (dir / file.getString)
  let lines := ((text.splitOn "\n").filter (· ≠ "")).toArray.map fun l =>
    ((l.splitOn " ").filter (· ≠ "")).map parseNat
  let some [a, n] := lines[0]? | throwError "bad header"
  let nat := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [Level.zero]) nat
  let listE' := fun (rows : Array (List ℕ)) =>
    listE listNat (rows.toList.map fun r => listE nat (r.map mkRawNatLit))
  let ns ← getCurrNamespace
  let full := fun (suffix : Name) => ns ++ name.getId ++ suffix
  let define := fun (suffix : Name) (type value : Expr) => liftCoreM <| addDecl <| .defnDecl {
    name := full suffix, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let prove := fun (suffix : Name) (type value : Expr) => liftCoreM <| addDecl <| .thmDecl {
    name := full suffix, levelParams := [], type, value }
  let clauses := (lines.extract (a + 1) (a + n + 1)).map fun r => (r.getD 0 0, r.getD 1 0)
  define `tree (mkConst ``Tree) (treeE clauses 0 clauses.size)
  -- long lists of descriptions are cut into parts
  let listList := mkApp (mkConst ``List [Level.zero]) listNat
  let mut gens := listE' #[]
  for j in (List.range ((a + 2999) / 3000)).reverse do
    let part := listE' (lines.extract (3000 * j + 1) (min (3000 * (j + 1)) a + 1))
    if a ≤ 3000 then gens := part else
      define (Name.mkSimple s!"gens{j}") listList part
      gens := mkApp3 (mkConst ``List.append [Level.zero]) listNat (mkConst (full (Name.mkSimple s!"gens{j}"))) gens
  define `gens listList gens
  let tree := mkConst (full `tree)
  -- cut the list of hints into parts
  let hints := lines.extract (a + n + 1) lines.size
  let mut parts : Array (ℕ × ℕ) := #[]
  let mut start := 0
  let mut size := 0
  for i in [0:hints.size] do
    size := size + hints[i]!.length
    if size > 12000 then
      parts := parts.push (start, i + 1); start := i + 1; size := 0
  parts := parts.push (start, hints.size)
  let true' := mkConst ``Bool.true
  let isTrue := fun (e : Expr) => mkApp3 (mkConst ``Eq [Level.zero.succ]) (mkConst ``Bool) e true'
  let refl := mkApp2 (mkConst ``Eq.refl [Level.zero.succ]) (mkConst ``Bool) true'
  let mut proofs : Array (Expr → Expr) := #[]
  let mut last := mkConst ``True
  for j in [0:parts.size] do
    let (lo, hi) := parts[j]!
    let suffix := Name.mkSimple s!"hints{j}"
    define suffix (mkApp (mkConst ``List [Level.zero]) listNat) (listE' (hints.extract lo hi))
    let hs := mkConst (full suffix)
    let k := mkRawNatLit (a + lo)
    if j + 1 < parts.size then
      let k' := mkRawNatLit (a + hi)
      prove (Name.mkSimple s!"ok{j}") (isTrue (mkApp4 (mkConst ``segmentOk) tree hs k' k)) refl
      let ok := mkConst (full (Name.mkSimple s!"ok{j}"))
      proofs := proofs.push fun e => mkAppN (mkConst ``refuted_of_segment) #[tree, k, k', hs, ok, e]
    else
      prove (Name.mkSimple s!"ok{j}") (isTrue (mkApp3 (mkConst ``stepsOk) tree hs k)) refl
      last := mkApp4 (mkConst ``refuted_of_steps) tree k hs (mkConst (full (Name.mkSimple s!"ok{j}")))
  prove `refuted (mkApp2 (mkConst ``Refuted) tree (mkRawNatLit a)) (proofs.foldr (fun f e => f e) last)

end Trailcore.Sat
