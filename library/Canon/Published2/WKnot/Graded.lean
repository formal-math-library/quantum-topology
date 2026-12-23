/-
The associated graded space of the Vassiliev filtration of long w-knots.
-/
import Canon.WKnot.FiniteType
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# The graded pieces of the Vassiliev filtration of long w-knots

The formal rational combinations of long w-knots are filtered by the number of semi-virtual
crossings that they resolve.  The quotients of consecutive steps are the pieces of the associated
graded space, on which the weight systems of finite type invariants are defined.

## Main definitions

* `Published2.WKnot.GradedPiece m`: the piece of degree `m`.
-/

noncomputable section

namespace Published2.WKnot

open _root_.WKnot

/-- The piece of degree `m` of the associated graded space of long w-knots: the step `m` of the
Vassiliev filtration of the formal rational combinations of long w-knots, which is spanned by the
resolutions of the diagrams with at least `m` semi-virtual crossings, modulo the step `m + 1`.

See more: bar-natan-dancso-w-knotted-ii p.9
See more: bar-natan-dancso-w-knotted-i p.25
Convention: for long w-knots the powers of the augmentation ideal are read as the steps of the Vassiliev filtration, as for braids in the first part, Exercise 2.13; rational coefficients. -/
def GradedPiece (m : ℕ) : Type :=
  ↥(vassilievFiltration m) ⧸ (vassilievFiltration (m + 1)).submoduleOf (vassilievFiltration m)
deriving AddCommGroup, Module ℚ

end Published2.WKnot
