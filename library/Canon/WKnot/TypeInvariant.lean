import Canon.WKnot.FiniteType

/-!
# Invariants of type `m` of long w-knots

A map on long w-knots with values in an abelian group is extended to the diagrams with
semi-virtual crossings by resolving every such crossing, and it is an invariant of type `m`
when the extension vanishes on the diagrams with more than `m` semi-virtual crossings
(Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*, Section 3.2).
-/

namespace WKnot

open Finset

variable {A : Type*} [AddCommGroup A]

/-- The extension of a map `V` on long w-knots to a singular diagram: the signed sum of the
values of `V` on the long w-knots obtained by keeping each semi-virtual crossing as a real
crossing or making it virtual. The sum runs over the sets `S` of semi-virtual crossings that
are kept; a kept crossing `i` contributes the factor `sign i` and a crossing made virtual
the factor `- sign i`. -/
def IsOfType.extension (V : LongWKnot → A) (K : SingularDiagram) : A :=
  ∑ S ∈ K.semivirtual.powerset,
    ((∏ i ∈ S, K.diagram.sign i) * ∏ i ∈ K.semivirtual \ S, -K.diagram.sign i) •
      V (LongWKnot.mk (K.diagram.erase (K.semivirtual \ S)))

/-- An **invariant of type `m`** of long w-knots with values in an abelian group `A`: a map
`V` from long w-knots to `A` whose extension to singular diagrams vanishes on every diagram
with more than `m` semi-virtual crossings.

See more: bar-natan-dancso-w-knotted-i p.25
See more: bar-natan-dancso-w-knotted-i p.25
Convention: a positive semi-virtual crossing stands for the positive crossing minus the virtual one and a negative semi-virtual crossing for the virtual crossing minus the negative one; long w-knots are framed, the first Reidemeister move not being imposed. -/
def IsOfType (V : LongWKnot → A) (m : ℕ) : Prop :=
  ∀ K : SingularDiagram, m < K.semivirtual.card → IsOfType.extension V K = 0

end WKnot
