import Trailcore.FailRules

/-!
# Universally invalid pairings: a valid split that contains one pair

The refutation is checked in parts.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

load_refutation Fail1 "data/failure1.txt"

theorem fail1 (φ : ℕ → Prop) : ¬ Model (failRules 339) φ :=
  Rules.no_model (gs := Fail1.gens) Fail1.refuted (by decide +kernel)
    (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel)
      (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel) rfl))))) φ

end Trailcore
