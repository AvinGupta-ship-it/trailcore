import Trailcore.Cores

/-!
# Trail cores with members of six elements

Computation 4.5 for `r = 6`.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

load_refutation Core62 "data/core6_2.txt"
load_refutation Core63 "data/core6_3.txt"
load_refutation Core64 "data/core6_4.txt"
load_refutation Core65 "data/core6_5.txt"

theorem core62 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 6 2) φ :=
  CoreModel.not_model (gs := Core62.gens) Core62.refuted (by decide +kernel) (by decide +kernel) φ
theorem core63 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 6 3) φ :=
  CoreModel.not_model (gs := Core63.gens) Core63.refuted (by decide +kernel) (by decide +kernel) φ
theorem core64 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 6 4) φ :=
  CoreModel.not_model (gs := Core64.gens) Core64.refuted (by decide +kernel) (by decide +kernel) φ
theorem core65 (φ : ℕ → Prop) : ¬ CoreModel (exchangeRules 6 5) φ :=
  CoreModel.not_model (gs := Core65.gens) Core65.refuted (by decide +kernel) (by decide +kernel) φ

/-- **Computation 4.5**: for `r ≤ 6` the trail cores with members of `r` elements are the base families of
identically self-dual matroids. The converse holds for all `r` (`isTrailCore_of_selfDual`). -/
theorem IsTrailCore.exists_matroid_of_six {T : Type} [DecidableEq T] {S : Finset T} {C : Set (Finset T)}
    (hC : IsTrailCore S C) (hr : #S ≤ 12) :
    ∃ N : Matroid T, N.E = S ∧ (∀ X : Finset T, N.IsBase X ↔ X ∈ C) ∧ ∀ B, N.IsBase B → N.IsBase (N.E \ B) := by
  obtain ⟨X, hX⟩ := hC.nonempty
  have h1 := hC.two_mul_card hX
  rcases Nat.lt_or_ge (#X) 6 with h2 | h2
  · exact hC.exists_matroid (by omega)
  · refine hC.exists_matroid_of (r := 6) (by omega) fun d hd hd' => ?_
    obtain rfl | rfl | rfl | rfl : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    exacts [core62, core63, core64, core65]

end Trailcore
