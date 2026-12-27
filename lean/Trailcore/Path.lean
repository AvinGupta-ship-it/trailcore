import Trailcore.Transducer

/-!
# Paths of stars

A sequence of vertices whose stars change by few edges, consecutive ones joined by all common edges of
one type. Property `K_n` gives colourings of all stars that follow each other. This is the second gadget
in the proof of Theorem 15.
-/

namespace Trailcore

variable {T : Type}

/-- The class vector at a vertex depends only on the star. -/
theorem cnt_cls_star {S S' V : Type} [Finite S] [Finite S'] {n : ℕ} (f : S → V) (v : V) (g : S' → S)
    (hg : Function.Injective g) (hf : ∀ s, f s = v ↔ ∃ a, g a = s) (τ : S → T) (c : S → Fin n) (k : Fin n) :
    cnt τ (cls f c v k) = cnt (τ ∘ g) (cls (fun _ => ()) (c ∘ g) () k) := by
  have : cls f c v k = (cls (fun _ => ()) (c ∘ g) () k).map ⟨g, hg⟩ := by
    ext s; rw [mem_cls, Finset.mem_map, hf]
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩; exact ⟨a, mem_cls.2 ⟨rfl, h⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (mem_cls.1 ha).2⟩
  rw [this, cnt_map]; rfl

/-- The slots of a star with `x t` edges of type `t`. -/
abbrev Star (x : T → ℕ) := Σ t, Fin (x t)

/-- The class vector of a colouring of a star. -/
noncomputable def starCnt [Finite T] {n : ℕ} {x : T → ℕ} (κ : Star x → Fin n) (i : Fin n) : T → ℕ :=
  cnt Sigma.fst (cls (fun _ : Star x => ()) κ () i)

theorem starCnt_apply [Finite T] {n : ℕ} {x : T → ℕ} (κ : Star x → Fin n) (i : Fin n) (t : T) :
    starCnt κ i t = (Finset.univ.filter fun k : Fin (x t) => κ ⟨t, k⟩ = i).card := by
  classical
  have h0 : starCnt κ i t = ((cls (fun _ : Star x => ()) κ () i).filter (Sigma.fst · = t)).card := by
    unfold starCnt cnt; congr!
  rw [h0]
  symm
  refine Finset.card_bij (fun k _ => ⟨t, k⟩) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.2 ⟨mem_cls.2 ⟨rfl, (Finset.mem_filter.1 hk).2⟩, rfl⟩
  · intro k _ k' _ h; exact sigma_mk_injective (β := fun t => Fin (x t)) h
  · rintro ⟨u, k⟩ hk
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    cases h2
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_cls.1 h1).2⟩, rfl⟩

theorem sum_starCnt [Finite T] {n : ℕ} {x : T → ℕ} (κ : Star x → Fin n) (t : T) :
    ∑ i, starCnt κ i t = x t := by
  unfold starCnt
  rw [cnt_apply_sum, ncard_sigma]

/-- If two colourings agree on the common edges of type `u`, the class vectors are comparable there. -/
theorem starCnt_le [Finite T] {n : ℕ} {x y : T → ℕ} (κ : Star x → Fin n) (η : Star y → Fin n) (u : T)
    (hxy : x u ≤ y u)
    (h : ∀ k, ∀ (h1 : k < x u) (h2 : k < y u), κ ⟨u, k, h1⟩ = η ⟨u, k, h2⟩) (i : Fin n) :
    starCnt κ i u ≤ starCnt η i u := by
  rw [starCnt_apply, starCnt_apply]
  refine Finset.card_le_card_of_injOn (Fin.castLE hxy) ?_ (fun a _ b _ h => Fin.castLE_injective hxy h)
  intro k hk
  have h1 := (Finset.mem_filter.1 hk).2
  refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
  rw [← h1]
  exact (h k k.2 (lt_of_lt_of_le k.2 hxy)).symm

/-- **Paths of stars.** Consecutive vertices `j`, `j + 1` are joined by all common edges of type
`ty j`. If all stars are sums of `n` members of `D`, there are decompositions of all stars that are
comparable along the joins. -/
theorem KonigN.path [Finite T] {D : Set (T → ℕ)} (hD : IsLowerSet D) {n : ℕ} (h : KonigN D n) (N : ℕ)
    (X : ℕ → T → ℕ) (ty : ℕ → T) (hty : ∀ j, ty j ≠ ty (j + 1))
    (hX : ∀ j ≤ N, ∃ x : Fin n → T → ℕ, (∀ i, x i ∈ D) ∧ ∀ t, ∑ i, x i t = X j t) :
    ∃ y : ℕ → Fin n → T → ℕ, (∀ j ≤ N, (∀ i, y j i ∈ D) ∧ ∀ t, ∑ i, y j i t = X j t) ∧
      ∀ j < N, (X j (ty j) ≤ X (j + 1) (ty j) → ∀ i, y j i (ty j) ≤ y (j + 1) i (ty j)) ∧
        (X (j + 1) (ty j) ≤ X j (ty j) → ∀ i, y (j + 1) i (ty j) ≤ y j i (ty j)) := by
  classical
  -- colourings of the single stars
  have h0 : ∀ j : Fin (N + 1), ∃ κ : Star (X j) → Fin n, ∀ i, starCnt κ i ∈ D := by
    intro j
    obtain ⟨x, hx, hs⟩ := hX j (Nat.lt_succ_iff.1 j.2)
    obtain ⟨κ, hκ⟩ := exists_colouring (Sigma.fst : Star (X j) → T) x (fun t => by rw [hs, ncard_sigma])
    exact ⟨κ, fun i => by unfold starCnt; rw [hκ]; exact hx i⟩
  choose κ hκ using h0
  let S := Σ j : Fin (N + 1), Star (X j)
  let v : S → Fin (N + 1) := Sigma.fst
  let τ : S → T := fun s => s.2.1
  have hstar : ∀ (c : S → Fin n) j k, cnt τ (cls v c j k) = starCnt (fun a => c ⟨j, a⟩) k := by
    intro c j k
    refine cnt_cls_star v j (fun a => (⟨j, a⟩ : S))
      (sigma_mk_injective (β := fun j : Fin (N + 1) => Star (X j))) ?_ τ c k
    rintro ⟨i, a⟩
    constructor
    · rintro rfl; exact ⟨a, rfl⟩
    · rintro ⟨b, hb⟩; exact (congrArg Sigma.fst hb).symm
  have hl : Allowed D v τ (fun s => κ s.1 s.2) := fun j k => by rw [hstar]; exact hκ j k
  let M := Σ j : Fin N, Fin (min (X j (ty j)) (X (j + 1) (ty j)))
  let lo : M → S := fun m => ⟨m.1.castSucc, ty m.1, m.2, lt_of_lt_of_le m.2.2 (min_le_left _ _)⟩
  let hi : M → S := fun m => ⟨m.1.succ, ty m.1, m.2, lt_of_lt_of_le m.2.2 (min_le_right _ _)⟩
  have ext' : ∀ (m m' : M), (m.1 : ℕ) = m'.1 → (m.2 : ℕ) = m'.2 → m = m' := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h1 h2
    obtain rfl : j = j' := Fin.ext h1
    obtain rfl : k = k' := Fin.ext h2
    rfl
  have val : ∀ {s s' : S}, s = s' → (s.1 : ℕ) = s'.1 ∧ s.2.1 = s'.2.1 ∧ (s.2.2 : ℕ) = s'.2.2 := by
    rintro s _ rfl; exact ⟨rfl, rfl, rfl⟩
  have hinj : ∀ (e : ℕ → Bool), (∀ j, e (j + 1) = !(e j)) →
      Function.Injective (fun m : M => if e m.1 then lo m else hi m) := by
    intro e he m m' h
    simp only at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨a, _, b⟩ := val h; exact ext' _ _ a b
    · obtain ⟨a, b, _⟩ := val h
      refine absurd b ?_
      have a' : (m.1 : ℕ) = m'.1 + 1 := a
      change ty m.1 ≠ ty m'.1
      rw [a']; exact (hty _).symm
    · obtain ⟨a, b, _⟩ := val h
      refine absurd b ?_
      have a' : (m.1 : ℕ) + 1 = m'.1 := a
      change ty m.1 ≠ ty m'.1
      rw [← a']; exact hty _
    · obtain ⟨a, _, b⟩ := val h
      exact ext' _ _ (Nat.succ_injective a) b
  let ev : ℕ → Bool := fun j => decide (j % 2 = 0)
  have hev : ∀ j, ev (j + 1) = !(ev j) := by
    intro j
    by_cases h : j % 2 = 0
    · have h' : (j + 1) % 2 ≠ 0 := by omega
      simp [ev, h, h']
    · have h' : (j + 1) % 2 = 0 := by omega
      simp [ev, h, h']
  obtain ⟨c, d, hc, hd, hcd⟩ := h.slots hD v v τ τ (fun m : M => if ev m.1 then lo m else hi m)
    (fun m : M => if !(ev m.1) then lo m else hi m) (hinj ev hev)
    (hinj (fun j => !(ev j)) (fun j => by rw [hev])) (fun m => by cases ev m.1 <;> rfl) _ _ hl hl
  -- the colouring of vertex `j` is read on the left for even `j` and on the right for odd `j`
  let ζ : ∀ j : Fin (N + 1), Star (X j) → Fin n := fun j a => if ev j then c ⟨j, a⟩ else d ⟨j, a⟩
  have hζ : ∀ (j : Fin N) k, ∀ (h1 : k < X j (ty j)) (h2 : k < X (j + 1) (ty j)),
      ζ j.castSucc ⟨ty j, k, h1⟩ = ζ j.succ ⟨ty j, k, h2⟩ := by
    intro j k h1 h2
    have h3 := hcd ⟨j, k, lt_min h1 h2⟩
    by_cases he : ev j = true
    · have e1 : ev (j.castSucc : Fin (N + 1)) = true := he
      have e2 : ¬ ev (j.succ : Fin (N + 1)) = true := by
        change ¬ ev ((j : ℕ) + 1) = true; rw [hev, he]; decide
      rw [ite_eq_left he, ite_eq_right (by rw [he]; decide)] at h3
      exact (ite_eq_left e1).trans (h3.trans (ite_eq_right e2).symm)
    · have e1 : ¬ ev (j.castSucc : Fin (N + 1)) = true := he
      have he' : ev j = false := by simpa using he
      have e2 : ev (j.succ : Fin (N + 1)) = true := by
        change ev ((j : ℕ) + 1) = true; rw [hev, he']; rfl
      rw [ite_eq_right he, ite_eq_left (by rw [he']; rfl)] at h3
      exact (ite_eq_right e1).trans (h3.symm.trans (ite_eq_left e2).symm)
  refine ⟨fun j i => if hj : j < N + 1 then starCnt (ζ ⟨j, hj⟩) i else 0, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < N + 1 := Nat.lt_succ_iff.2 hj
    simp only [hj', dite_true]
    refine ⟨fun i => ?_, fun t => sum_starCnt _ t⟩
    cases he : ev j
    · have : ζ ⟨j, hj'⟩ = fun a => d ⟨⟨j, hj'⟩, a⟩ := by funext a; simp [ζ, he]
      rw [this, ← hstar]; exact hd _ _
    · have : ζ ⟨j, hj'⟩ = fun a => c ⟨⟨j, hj'⟩, a⟩ := by funext a; simp [ζ, he]
      rw [this, ← hstar]; exact hc _ _
  · have hj1 : j < N + 1 := by omega
    have hj2 : j + 1 < N + 1 := by omega
    simp only [hj1, hj2, dite_true]
    refine ⟨fun hle i => ?_, fun hle i => ?_⟩
    · exact starCnt_le (x := X j) (y := X (j + 1)) _ _ _ hle (fun k h1 h2 => hζ ⟨j, hj⟩ k h1 h2) i
    · exact starCnt_le (x := X (j + 1)) (y := X j) _ _ _ hle (fun k h1 h2 => (hζ ⟨j, hj⟩ k h2 h1).symm) i

end Trailcore
