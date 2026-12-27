import Trailcore.Konig

/-!
# Sufficient conditions for the Kőnig property

* `SBRO`: strongly base reorderable matroids, as defined by Bérczi and Schwarcz.
* `SBRO.konig`: they have the Kőnig property (Remark 4.4); `SBRO.common_cover` is Theorem 5 of
  Bérczi and Schwarcz, which contains the theorem of Davies and McDiarmid.
* `SelfDualDominated.konig`: Theorem 4.
* `konig_edge_colouring`: Kőnig's theorem for bipartite multigraphs.
-/

namespace Trailcore

variable {T : Type} [DecidableEq T]

/-- Strongly base reorderable matroids: for all bases `A`, `B` there are bases `A'`, `B'` with the same
intersection and union and a bijection `φ` between their differences such that `(A' \ X) ∪ φ(X)` is a
basis for every `X ⊆ A' \ B'`. -/
def SBRO (M : Matroid T) : Prop :=
  ∀ A B : Finset T, M.IsBase (A : Set T) → M.IsBase (B : Set T) →
    ∃ A' B' : Finset T, M.IsBase (A' : Set T) ∧ M.IsBase (B' : Set T) ∧ A' ∩ B' = A ∩ B ∧
      A' ∪ B' = A ∪ B ∧ ∃ φ : T → T, Set.BijOn φ (A' \ B' : Finset T) (B' \ A' : Finset T) ∧
        ∀ X ⊆ A' \ B', M.IsBase ((A' \ X ∪ X.image φ : Finset T) : Set T)

/-- A pairing of `S`, given by an involution without fixed points, is universally valid for the
family `R` if every transversal belongs to `R`. -/
def UniversallyValid (S : Finset T) (R : Set (Finset T)) (σ : T → T) : Prop :=
  (∀ p ∈ S, σ p ∈ S) ∧ (∀ p ∈ S, σ (σ p) = p) ∧ (∀ p ∈ S, σ p ≠ p) ∧
    ∀ X ⊆ S, (∀ p ∈ S, (p ∈ X ↔ σ p ∉ X)) → X ∈ R

/-- Every block minor is reducible. -/
def Reducible (M : Matroid T) : Prop :=
  ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) →
    ∃ σ, UniversallyValid (symmDiff B B') (splits M B B') σ

theorem Reducible.reroutable {M : Matroid T} (h : Reducible M) : Reroutable M := by
  intro B B' hB hB'
  obtain ⟨σ, h1, h2, h3, h4⟩ := h B B' hB hB'
  refine ⟨_, ?_, isRerouting_of_pairing _ σ h1 h2 h3⟩
  rintro X ⟨h5, h6⟩
  exact h4 X h5 h6

/-- **Lemma 0.5.** A matroid is strongly base reorderable if and only if every block minor is
reducible. -/
theorem sbro_iff_reducible {M : Matroid T} : SBRO M ↔ Reducible M := by
  constructor
  · intro h A B hA hB
    obtain ⟨A', B', hA', hB', hi, hu, φ, hφ, hX⟩ := h A B hA hB
    have hsd : symmDiff A B = symmDiff A' B' := by
      ext x
      have h1 := Finset.ext_iff.1 hi x
      have h2 := Finset.ext_iff.1 hu x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_symmDiff] at *; tauto
    have hmapsto : ∀ x ∈ A' \ B', φ x ∈ B' \ A' := fun x hx => by
      exact_mod_cast hφ.mapsTo (by exact_mod_cast hx)
    have hsurj : ∀ y ∈ B' \ A', ∃ x ∈ A' \ B', φ x = y := fun y hy => by
      obtain ⟨x, hx, e⟩ := hφ.surjOn (by exact_mod_cast hy : y ∈ ((B' \ A' : Finset T) : Set T))
      exact ⟨x, by exact_mod_cast hx, e⟩
    have hinj : ∀ x ∈ A' \ B', ∀ y ∈ A' \ B', φ x = φ y → x = y := fun x hx y hy e =>
      hφ.injOn (by exact_mod_cast hx) (by exact_mod_cast hy) e
    choose! ψ hψ1 hψ2 using hsurj
    let σ : T → T := fun x => if x ∈ A' then φ x else ψ x
    have hS : ∀ x, x ∈ symmDiff A' B' ↔ x ∈ A' \ B' ∨ x ∈ B' \ A' := fun x => by
      simp [Finset.mem_symmDiff]
    have hσ1 : ∀ x ∈ A' \ B', σ x = φ x := fun x hx => by simp [σ, (Finset.mem_sdiff.1 hx).1]
    have hσ2 : ∀ x ∈ B' \ A', σ x = ψ x := fun x hx => by simp [σ, (Finset.mem_sdiff.1 hx).2]
    have hψφ : ∀ x ∈ A' \ B', ψ (φ x) = x := fun x hx =>
      hinj _ (hψ1 _ (hmapsto x hx)) _ hx (hψ2 _ (hmapsto x hx))
    refine ⟨σ, ?_, ?_, ?_, ?_⟩
    · intro p hp; rw [hsd, hS] at hp ⊢
      rcases hp with hp | hp
      · rw [hσ1 p hp]; exact .inr (hmapsto p hp)
      · rw [hσ2 p hp]; exact .inl (hψ1 p hp)
    · intro p hp; rw [hsd, hS] at hp
      rcases hp with hp | hp
      · rw [hσ1 p hp, hσ2 _ (hmapsto p hp), hψφ p hp]
      · rw [hσ2 p hp, hσ1 _ (hψ1 p hp), hψ2 p hp]
    · intro p hp e; rw [hsd, hS] at hp
      rcases hp with hp | hp
      · rw [hσ1 p hp] at e
        have := hmapsto p hp; rw [e] at this
        exact (Finset.mem_sdiff.1 this).2 (Finset.mem_sdiff.1 hp).1
      · rw [hσ2 p hp] at e
        have := hψ1 p hp; rw [e] at this
        exact (Finset.mem_sdiff.1 this).2 (Finset.mem_sdiff.1 hp).1
    · -- every transversal is `(A' \ X) ∪ φ(X)` minus the common part
      have main : ∀ Y ⊆ symmDiff A' B', (∀ p ∈ symmDiff A' B', (p ∈ Y ↔ σ p ∉ Y)) →
          M.IsBase ((A' ∩ B' ∪ Y : Finset T) : Set T) := by
        intro Y hY hσY
        have := hX ((A' \ B') \ Y) Finset.sdiff_subset
        convert this using 2
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro (⟨h1, h2⟩ | h1)
          · exact .inl ⟨h1, by tauto⟩
          · rcases (hS x).1 (hY h1) with h2 | h2
            · exact .inl ⟨(Finset.mem_sdiff.1 h2).1, by tauto⟩
            · refine .inr ⟨ψ x, ?_, hψ2 x h2⟩
              have h3 := (hσY x (hY h1)).1 h1
              rw [hσ2 x h2] at h3
              exact ⟨Finset.mem_sdiff.1 (hψ1 x h2), h3⟩
        · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩)
          · by_cases h3 : x ∈ B'
            · exact .inl ⟨h1, h3⟩
            · right; by_contra h4; exact h2 ⟨⟨h1, h3⟩, h4⟩
          · right
            have h1' : y ∈ A' \ B' := Finset.mem_sdiff.2 h1
            have h3 := hσY y ((hS y).2 (.inl h1'))
            rw [hσ1 y h1'] at h3
            by_contra h4; exact h2 (h3.2 h4)
      intro X hXS hσX
      rw [hsd] at hXS hσX
      refine ⟨by rw [hsd]; exact hXS, ?_, ?_⟩
      · rw [← hi]; exact main X hXS hσX
      · rw [← hi, hsd]
        refine main _ Finset.sdiff_subset fun p hp => ?_
        have h1 := hσX p hp
        have h2 : σ p ∈ symmDiff A' B' := by
          rw [hS] at hp ⊢
          rcases hp with hp | hp
          · rw [hσ1 p hp]; exact .inr (hmapsto p hp)
          · rw [hσ2 p hp]; exact .inl (hψ1 p hp)
        simp only [Finset.mem_sdiff, hp, h2, true_and]; tauto
  · intro h A B hA hB
    obtain ⟨σ, h1, h2, h3, h4⟩ := h A B hA hB
    -- take any transversal as the new difference
    obtain ⟨X, hX⟩ := (isRerouting_of_pairing _ σ h1 h2 h3).nonempty
    obtain ⟨hXS, hXσ⟩ := hX
    have hval := h4 X hXS hXσ
    set S := symmDiff A B with hSdef
    have hdis : ∀ x ∈ S, x ∉ A ∩ B := fun x hx hm => by
      simp only [hSdef, Finset.mem_symmDiff, Finset.mem_inter] at hx hm; tauto
    have e1 : (A ∩ B ∪ X) \ (A ∩ B ∪ (S \ X)) = X := by
      ext x; have a1 := hdis x; have a2 := @hXS x
      simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto
    have e2 : (A ∩ B ∪ (S \ X)) \ (A ∩ B ∪ X) = S \ X := by
      ext x; have a1 := hdis x
      simp only [Finset.mem_sdiff, Finset.mem_union] at *; tauto
    refine ⟨A ∩ B ∪ X, A ∩ B ∪ (S \ X), hval.2.1, hval.2.2, ?_, ?_, σ, ?_, ?_⟩
    · ext x; have a1 := hdis x; have a2 := @hXS x
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at *; tauto
    · ext x; have a2 := @hXS x
      have a3 : x ∈ S ↔ (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A) := by simp [hSdef, Finset.mem_symmDiff]
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
    · rw [e1, e2]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        have hx : x ∈ X := by exact_mod_cast hx
        exact_mod_cast Finset.mem_sdiff.2 ⟨h1 x (hXS hx), (hXσ x (hXS hx)).1 hx⟩
      · intro x hx y hy e
        have hx : x ∈ X := by exact_mod_cast hx
        have hy : y ∈ X := by exact_mod_cast hy
        rw [← h2 x (hXS hx), ← h2 y (hXS hy)]; exact congrArg σ e
      · intro y hy
        have hy : y ∈ S \ X := by exact_mod_cast hy
        obtain ⟨hyS, hyX⟩ := Finset.mem_sdiff.1 hy
        refine ⟨σ y, ?_, h2 y hyS⟩
        have := hXσ y hyS
        have : σ y ∈ X := by tauto
        exact_mod_cast this
    · rw [e1]
      intro Y hY
      have hYS := hY.trans hXS
      have := (h4 (X \ Y ∪ Y.image σ) ?_ ?_).2.1
      · convert this using 2
        ext x; have a1 := hdis x; have a2 := @hYS x
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at *; tauto
      · intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hXS (Finset.mem_sdiff.1 hx).1
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx; exact h1 y (hYS hy)
      · intro p hp
        have him : ∀ x ∈ S, (x ∈ Y.image σ ↔ σ x ∈ Y) := by
          intro x hx
          rw [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩; rw [h2 y (hYS hy)]; exact hy
          · intro h; exact ⟨σ x, h, h2 x hx⟩
        have b1 := him p hp
        have b2 := him (σ p) (h1 p hp)
        rw [h2 p hp] at b2
        have b3 := hXσ p hp
        have b4 := @hY p
        have b5 := @hY (σ p)
        simp only [Finset.mem_union, Finset.mem_sdiff]
        rw [b1, b2]; tauto

/-- Strongly base reorderable matroids have the Kőnig property. -/
theorem SBRO.konig [Finite T] {M : Matroid T} (h : SBRO M) : Konig M :=
  (sbro_iff_reducible.1 h).reroutable.konig

/-- The covering equality for two strongly base reorderable matroids (Bérczi and Schwarcz, Theorem 5). -/
theorem SBRO.common_cover [Finite T] {M M' : Matroid T} (hM : SBRO M) (hM' : SBRO M') {n : ℕ}
    (l r : T → Fin n) (hl : ∀ i, M.Indep {t | l t = i}) (hr : ∀ i, M'.Indep {t | r t = i}) :
    ∃ c : T → Fin n, ∀ i, M.Indep {t | c t = i} ∧ M'.Indep {t | c t = i} :=
  (sbro_iff_reducible.1 hM).reroutable.common_cover (sbro_iff_reducible.1 hM').reroutable l r hl hr

/-- Every block minor has at least the bases of an identically self-dual matroid. -/
def SelfDualDominated (M : Matroid T) : Prop :=
  ∀ B B' : Finset T, M.IsBase (B : Set T) → M.IsBase (B' : Set T) →
    ∃ N : Matroid T, N.E = (symmDiff B B' : Finset T) ∧ (∀ X, N.IsBase X → N.IsBase (N.E \ X)) ∧
      ∀ X : Finset T, N.IsBase (X : Set T) → M.IsBase ((B ∩ B' ∪ X : Finset T) : Set T)

theorem SelfDualDominated.reroutable {M : Matroid T} (h : SelfDualDominated M) : Reroutable M := by
  intro B B' hB hB'
  obtain ⟨N, hE, hsd, hdom⟩ := h B B' hB hB'
  have hcore := isTrailCore_of_selfDual N _ hE hsd
  exact ⟨_, fun X hX => ⟨hcore.subset X hX, hdom X hX, hdom _ (hcore.compl X hX)⟩, hcore.isRerouting⟩

/-- **Theorem 4 (self-dual domination).** -/
theorem SelfDualDominated.konig [Finite T] {M : Matroid T} (h : SelfDualDominated M) : Konig M :=
  h.reroutable.konig

omit [DecidableEq T] in
/-- **Kőnig's edge-colouring theorem**: a finite bipartite multigraph in which every vertex has at most
`n` edges has a proper `n`-edge-colouring. -/
theorem konig_edge_colouring {E L R : Type} [Finite E] [Finite L] [Finite R] (left : E → L)
    (right : E → R) (n : ℕ) (hL : ∀ v, {e | left e = v}.ncard ≤ n)
    (hR : ∀ v, {e | right e = v}.ncard ≤ n) :
    ∃ c : E → Fin n, (∀ e e', left e = left e' → c e = c e' → e = e') ∧
      ∀ e e', right e = right e' → c e = c e' → e = e' := by
  classical
  -- the free matroid on one type
  let M : Matroid Unit := Matroid.freeOn Set.univ
  have hM : SBRO M := by
    intro A B hA hB
    have hu : ∀ A : Finset Unit, M.IsBase (A : Set Unit) → A = Finset.univ := by
      intro A hA
      have := Matroid.freeOn_isBase_iff.1 hA
      exact_mod_cast this
    obtain rfl := hu A hA
    obtain rfl := hu B hB
    refine ⟨_, _, hA, hB, rfl, rfl, id, by simp, fun X hX => ?_⟩
    obtain rfl : X = ∅ := by simpa using hX
    simpa using hA
  have key : ∀ {V : Type} (f : E → V) (c : E → Fin n), Allowed (indepSys M) f (fun _ => ()) c ↔
      ∀ e e', f e = f e' → c e = c e' → e = e' := by
    intro V f c
    simp only [Allowed, cnt_mem_indepSys]
    constructor
    · intro h e e' h1 h2
      exact (h (f e) (c e)).1 (mem_cls.2 ⟨rfl, rfl⟩) (mem_cls.2 ⟨h1.symm, h2.symm⟩) rfl
    · intro h v i
      refine ⟨fun e he e' he' _ => ?_, by simp [M]⟩
      obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 he)
      obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 he')
      exact h e e' (h1.trans h3.symm) (h2.trans h4.symm)
  have cover : ∀ {V : Type} (f : E → V), (∀ v, {e | f e = v}.ncard ≤ n) → ∀ v, ∃ c : E → Fin n,
      ∀ i, cnt (fun _ : E => ()) (cls f c v i) ∈ indepSys M := by
    intro V f hf v
    have hfin : {e | f e = v}.Finite := Set.toFinite _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty E ∨ Nonempty E := isEmpty_or_nonempty E
      rcases this with h | ⟨⟨e⟩⟩
      · exact ⟨h.elim, fun i => i.elim0⟩
      · have := hf (f e)
        rw [Nat.le_zero, Set.ncard_eq_zero] at this
        exact absurd (show e ∈ {e' | f e' = f e} from rfl) (by rw [this]; simp)
    · obtain ⟨g, hg⟩ : ∃ g : {e | f e = v} → Fin n, Function.Injective g := by
        have := Fintype.ofFinite {e | f e = v}
        have h1 : Fintype.card {e | f e = v} ≤ Fintype.card (Fin n) := by
          rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hf v
        obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h1
        exact ⟨g, g.injective⟩
      refine ⟨fun e => if h : f e = v then g ⟨e, h⟩ else ⟨0, hn⟩, fun i => ?_⟩
      rw [cnt_mem_indepSys]
      refine ⟨fun e he e' he' _ => ?_, by simp [M]⟩
      obtain ⟨h1, h2⟩ := mem_cls.1 (Finset.mem_coe.1 he)
      obtain ⟨h3, h4⟩ := mem_cls.1 (Finset.mem_coe.1 he')
      simp only [h1, h3, dite_true] at h2 h4
      exact congrArg Subtype.val (hg (h2.trans h4.symm))
  obtain ⟨c, h1, h2⟩ := hM.konig n ⟨E, L, R, left, right, fun _ => ()⟩ ⟨cover left hL, cover right hR⟩
  exact ⟨c, (key left c).1 h1, (key right c).1 h2⟩

end Trailcore
