/-
Turaev genus zero characterises alternating links: statement.
-/
import Canon.Diagram.Reduced
import Canon.StandardForms.TuraevGenusZero

/-!
# Turaev genus zero

The Turaev genus of a link vanishes exactly for the alternating links.
-/

namespace StandardForms.TuraevGenusZero

open Diagram

/-- **Turaev genus zero characterises alternating links.**  The Turaev genus of every diagram, in
one piece or several, is a non-negative integer, equal to `(2 + c - s_A - s_B) / 2` when the
diagram is connected; and a link, given by any of its diagrams `D`, has Turaev genus `0` if and
only if it is alternating.

Catalogue: qt-thm-w-std-turaev-genus-zero-characterises-alternating-diag -/
theorem linkTuraevGenus_eq_zero_iff :
    (∀ D : PD, 0 ≤ D.turaevGenus ∧
      (D.IsConnected →
        2 * D.turaevGenus =
          2 + (D.numCrossings : ℤ) - D.numCircles (fun _ : Fin D.numCrossings => false) -
            D.numCircles (fun _ : Fin D.numCrossings => true))) ∧
      ∀ D : PD, linkTuraevGenus D = 0 ↔ IsAlternatingLink D :=
  sorry

end StandardForms.TuraevGenusZero
