import Trailcore.FailRules

/-!
# Universally invalid pairings: a valid split that contains two pairs

The refutation is checked in parts.
-/

namespace Trailcore

open Masks Trailcore.Sat Finset

load_refutation Fail2 "data/failure2.txt"

theorem fail2 (φ : ℕ → Prop) : ¬ Model (failRules 271) φ :=
  Rules.no_model (gs := Fail2.gens) Fail2.refuted (by decide +kernel)
    (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel)
      (axiomsOk_append (by decide +kernel) (axiomsOk_append (by decide +kernel) rfl))))) φ

end Trailcore
