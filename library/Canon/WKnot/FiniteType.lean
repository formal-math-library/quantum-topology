import Canon.WKnot.GaussDiagram
import Canon.WKnot.ArrowSpace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Finite type invariants of long w-knots

Semi-virtual crossings, the Vassiliev filtration of the formal span of long w-knots and
expansions (universal finite type invariants), following Bar-Natan and Dancso, *Finite type
invariants of w-knotted objects I*, Sections 2.3, 3.2 and 3.3.
-/

namespace WKnot

open Finset

/-- A **singular long w-knot diagram**: a long w-knot diagram some of whose crossings are
declared semi-virtual. A positive semi-virtual crossing stands for the positive crossing
minus the virtual crossing, a negative one for the virtual crossing minus the negative
crossing.

See more: bar-natan-dancso-w-knotted-i p.25
Convention: a singular diagram is kept as a Gauss diagram in which every semi-virtual crossing is drawn as a real crossing of the same sign, together with the set of the numbers of its semi-virtual crossings. -/
structure SingularDiagram where
  /-- The diagram, with all its real and semi-virtual crossings drawn as real crossings. -/
  diagram : LongGaussDiagram
  /-- The numbers of the semi-virtual crossings. -/
  semivirtual : Finset ℕ
  /-- The semi-virtual crossings are crossings of the diagram. -/
  subset : semivirtual ⊆ range diagram.crossings

namespace SingularDiagram

/-- The **resolution** of a singular diagram, a formal rational combination of long
w-knots: every semi-virtual crossing is replaced by the difference that it stands for. The
sum runs over the sets `S` of semi-virtual crossings that are kept as real crossings, the
others being made virtual; a kept crossing `i` contributes the factor `sign i` and a
removed one the factor `- sign i`.

See more: bar-natan-dancso-w-knotted-i p.25
See more: bar-natan-dancso-w-knotted-i p.15
Convention: signs as in Section 3.2 for knots: a positive semi-virtual crossing is the positive crossing minus the virtual one, a negative semi-virtual crossing is the virtual crossing minus the negative one. -/
noncomputable def resolution (K : SingularDiagram) : LongWKnot →₀ ℚ :=
  ∑ S ∈ K.semivirtual.powerset,
    ((∏ i ∈ S, (K.diagram.sign i : ℚ)) * ∏ i ∈ K.semivirtual \ S, (-(K.diagram.sign i : ℚ))) •
      Finsupp.single (LongWKnot.mk (K.diagram.erase (K.semivirtual \ S))) 1

/-- The arrow diagram under a singular diagram: the passages through the semi-virtual
crossings are kept in their order along the skeleton, an over passage as a tail and an under
passage as a head, and the passages through the real crossings and all signs are dropped. -/
def arrowDiagram (K : SingularDiagram) : ArrowDiagram :=
  ArrowDiagram.ofWord
    ((K.diagram.word.filter (fun x => (arrowOf x).1 ∈ K.semivirtual)).map
      (Sum.elim (fun a => Sum.inl a.1) (fun a => Sum.inr a.1)))

/-- The **underlying arrow diagram** of a singular diagram, as an element of the space of
arrow diagrams: one arrow for each semi-virtual crossing, running from the over strand to
the under strand; the real crossings and all signs are forgotten.

See more: bar-natan-dancso-w-knotted-i p.14
See more: bar-natan-dancso-w-knotted-i p.13 -/
noncomputable def symbol (K : SingularDiagram) : ArrowSpace :=
  ArrowSpace.of K.arrowDiagram

end SingularDiagram

/-- The **Vassiliev filtration** of the formal rational span of long w-knots: its `m`-th
step is spanned by the resolutions of the singular diagrams with at least `m` semi-virtual
crossings.

See more: standard textbooks
Convention: the source (Section 3.2) only declares an invariant to be of type m when it vanishes on the w-knots with more than m semi-virtual crossings; this is the filtration whose step m + 1 those invariants kill: step m is spanned by the resolutions of the diagrams with at least m such crossings. -/
noncomputable def vassilievFiltration (m : ℕ) : Submodule ℚ (LongWKnot →₀ ℚ) :=
  Submodule.span ℚ {x | ∃ K : SingularDiagram, m ≤ K.semivirtual.card ∧ x = K.resolution}

/-- An **expansion** (universal finite type invariant) of long w-knots: a linear map `Z`
from the formal span of long w-knots to the graded completion of the space of arrow
diagrams that satisfies the universality condition: on a singular diagram with `m`
semi-virtual crossings, `Z` has no terms of degree less than `m`, and its term of degree
`m` is the underlying arrow diagram.

See more: bar-natan-dancso-w-knotted-i p.14
See more: bar-natan-dancso-w-knotted-i p.27 -/
def IsExpansion (Z : (LongWKnot →₀ ℚ) →ₗ[ℚ] ArrowSpace.Completion) : Prop :=
  ∀ K : SingularDiagram,
    (∀ k ∈ range K.semivirtual.card, Z K.resolution k = 0) ∧
      (Z K.resolution K.semivirtual.card : ArrowSpace) = K.symbol

end WKnot
