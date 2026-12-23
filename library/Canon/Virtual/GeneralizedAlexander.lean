/-
The generalised Alexander polynomial of a virtual link and Sawollek's polynomial.
-/
import Canon.Virtual.DiagramMoves
import Canon.Lemmas.Reidemeister.GaussOfPD
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The generalised Alexander polynomial

An oriented virtual link diagram is cut at its classical crossings into short arcs.  Each classical
crossing gives two linear relations between the four short arcs at it, the rows of a matrix `M - P`
with one block of `M` for each crossing and `P` recording the successor of each arc.  Its
determinant is the generalised Alexander polynomial; at `s⁻¹`, `t⁻¹` the rows present the Alexander
module over `ℤ[s, s⁻¹, t, t⁻¹]`.  Sawollek's polynomial is another determinant of this form, on
half-edges.

A passage is a pair of a classical crossing and the answer to "over?".

## Main definitions

* `Virtual.OrientedDiagram.numCrossingFreeComponents`: the components that meet no classical
  crossing.
* `Virtual.OrientedDiagram.relationMatrix`: the matrix `M - P` on short arcs.
* `Virtual.OrientedDiagram.generalizedAlexanderPolynomial`: the polynomial `det (M - P)`.
* `Virtual.OrientedDiagram.alexanderModule`: the module presented by the relations.
* `Virtual.OrientedDiagram.sawollekPolynomial`: the polynomial `Z_D(x, y)`.
* `Virtual.OrientedDiagram.IsClassical`: the virtual link has a classical diagram.
-/

open Reidemeister

namespace Virtual

/-- The ring `Λ = ℤ[s, s⁻¹, t, t⁻¹]` of Laurent polynomials in two commuting variables:
`AddMonoidAlgebra.single (i, j) a` is `a sⁱ tʲ`.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the group ring of ℤ × ℤ over ℤ, the pair (i, j) standing for the monomial sⁱ tʲ. -/
abbrev AlexanderRing : Type := AddMonoidAlgebra ℤ (ℤ × ℤ)

/-- The variable `s` of `ℤ[s, s⁻¹, t, t⁻¹]`, a unit.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the monomial at (1, 0) of the group ring of ℤ × ℤ. -/
noncomputable def sUnit : AlexanderRingˣ :=
  (AddMonoidAlgebra.of ℤ (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd (1, 0))

/-- The variable `t` of `ℤ[s, s⁻¹, t, t⁻¹]`, a unit.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the monomial at (0, 1) of the group ring of ℤ × ℤ. -/
noncomputable def tUnit : AlexanderRingˣ :=
  (AddMonoidAlgebra.of ℤ (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd (0, 1))

namespace OrientedDiagram

variable (X : OrientedDiagram)

/-- The virtual crossings, in increasing order. -/
def virtualCrossings : List X.code.Crossing :=
  (List.finRange X.code.numCrossings).filter fun c => X.isVirtual c

/-- The number `m` of components that meet no classical crossing: the curves without any
crossing, and the curves all of whose crossings are virtual.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: counted as the closed curves that are left when every strand is pulled straight through the virtual crossings. -/
def numCrossingFreeComponents : ℕ :=
  X.code.loops + X.code.closedStrands X.virtualCrossings

/-- A passage through a classical crossing, over if the second component is true. -/
abbrev Passage : Type := X.ClassicalCrossing × Bool

/-- The short arcs: the one that enters each passage through a classical crossing, and one for each
component that meets no classical crossing. -/
abbrev SemiArc : Type := X.Passage ⊕ Fin X.numCrossingFreeComponents

/-- The semi-arc that leaves the passage `q` arrives at the passage `p`, virtual crossings being
ignored. -/
def JoinedTo (q p : X.Passage) : Prop :=
  X.code.straightened X.virtualCrossings (pdOutDart X.code X.orientation (q.1.1, q.2)) =
    pdInDart X.code X.orientation (p.1.1, p.2)

instance (q p : X.Passage) : Decidable (X.JoinedTo q p) := by
  unfold JoinedTo; infer_instance

variable {R : Type*} [CommRing R]

/-- The matrix `M - P` at units `s`, `t` of a commutative ring, a short arc being named by the
passage that it enters.  `M` has a block for each classical crossing, `(1/t, 1 - 1/(st); 0, 1/s)`
(under before over) at a positive one and `(s, 0; 1 - st, t)` (over before under) at a negative
one, and `P` has a `1` where the short arc of the row is followed by that of the column.  A
component without classical crossings adds a column of zeros.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the short arcs are named by the passage (crossing, over or under) that they enter, the rows and columns in one order; a positive crossing is the right-handed one; a component without classical crossings gives a zero column. -/
def relationMatrix (s t : Rˣ) : Matrix X.Passage X.SemiArc R := fun u e =>
  match e with
  | Sum.inr _ => 0
  | Sum.inl v =>
    (if u.1 = v.1 then
      if X.code.sign X.orientation u.1 = 1 then
        match u.2, v.2 with
        | true, true => ((s⁻¹ : Rˣ) : R)
        | true, false => 0
        | false, true => 1 - (((s * t)⁻¹ : Rˣ) : R)
        | false, false => ((t⁻¹ : Rˣ) : R)
      else
        match u.2, v.2 with
        | true, true => (s : R)
        | true, false => 0
        | false, true => 1 - (s : R) * t
        | false, false => (t : R)
    else 0) - if X.JoinedTo u v then 1 else 0

/-- The square matrix `M - P` in the short arcs that enter classical crossings. -/
def squareMatrix (s t : Rˣ) : Matrix X.Passage X.Passage R :=
  (X.relationMatrix s t).submatrix id Sum.inl

/-- The generalised Alexander polynomial `Δ⁰(s, t) = det (M - P)` at units `s`, `t` of a
commutative ring, and `0` when some component meets no classical crossing.  With both strands
pointing up, `a`, `b` the lower left and right and `c`, `d` the upper left and right ends, its
equations are, up to units, `c = s b`, `d = t a + (1 - s t) b` if the over strand runs from lower
right to upper left, and `a = s d`, `b = t c + (1 - s t) d` if it runs from lower left to upper
right.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the short arcs are named by the passage that they enter, the rows and columns in one order; a positive crossing is the right-handed one; 0 when some component meets no classical crossing, and 1 for the diagram with no curve, outside the source's domain. -/
def generalizedAlexanderPolynomial (s t : Rˣ) : R :=
  if X.numCrossingFreeComponents = 0 then (X.squareMatrix s t).det else 0

/-- The combinations of the relations at units `s`, `t`. -/
def relationSubmodule (s t : Rˣ) : Submodule R (X.SemiArc → R) :=
  Submodule.span R (Set.range (X.relationMatrix s t))

/-- The Alexander module at units `s`, `t` of a commutative ring: one generator for each short
arc, a component without classical crossings being one short arc, subject to the rows of
`M - P`.  At `s⁻¹`, `t⁻¹` its relations at a crossing of sign `ε` are `d = s^ε b` and
`c = t^ε a + (1 - s^ε t^ε) b`, where `a`, `b` arrive under and over and `c`, `d` leave under and
over.

See more: boden-chrisman-virtual-concordance-generalized p.4
See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: presented by the rows of the printed M - P at any units, so its square determinant is Δ⁰(s, t); a component without classical crossings is a generator in no relation. -/
def alexanderModule (s t : Rˣ) : Type _ :=
  (X.SemiArc → R) ⧸ X.relationSubmodule s t

instance (s t : Rˣ) : AddCommGroup (X.alexanderModule s t) :=
  inferInstanceAs (AddCommGroup ((X.SemiArc → R) ⧸ X.relationSubmodule s t))

instance (s t : Rˣ) : Module R (X.alexanderModule s t) :=
  inferInstanceAs (Module R ((X.SemiArc → R) ⧸ X.relationSubmodule s t))

/-- The dart of a half-edge at the crossing `c` of the diagram turned so that both strands run
down: at the bottom if `out` is true, on the left if `left` is true.  A left dart is one whose
next dart counterclockwise leaves the crossing. -/
def halfEdge (c : X.code.Crossing) (out left : Bool) : X.code.Dart :=
  if X.orientation.out (c, 0) = out ∧ X.orientation.out (c, 1) = left then (c, 0)
  else if X.orientation.out (c, 1) = out ∧ X.orientation.out (c, 2) = left then (c, 1)
  else if X.orientation.out (c, 2) = out ∧ X.orientation.out (c, 3) = left then (c, 2)
  else (c, 3)

/-- The permutation matrix `P` of Sawollek: the entry at `(j, b)`, `(i, a)` is `1` if the half-edge
`i_a⁺` leaving `i` and the half-edge `j_b⁻` arriving at `j` lie on one edge, virtual crossings
being ignored.  The second component is true for left. -/
def joinMatrix : Matrix X.Passage X.Passage R := fun u v =>
  if X.code.straightened X.virtualCrossings (X.halfEdge v.1.1 true v.2) =
      X.halfEdge u.1.1 false u.2 then 1 else 0

/-- The block matrix `M` of Sawollek, with `M₊ = (1 - x, -y; -x/y, 0)` at a positive and
`M₋ = (0, -y/x; -1/y, 1 - 1/x)` at a negative crossing, left before right. -/
def blockMatrix (x y : Rˣ) : Matrix X.Passage X.Passage R := fun u v =>
  if u.1 = v.1 then
    if X.code.sign X.orientation u.1 = 1 then
      match u.2, v.2 with
      | true, true => 1 - (x : R)
      | true, false => -(y : R)
      | false, true => -((x * y⁻¹ : Rˣ) : R)
      | false, false => 0
    else
      match u.2, v.2 with
      | true, true => 0
      | true, false => -((x⁻¹ * y : Rˣ) : R)
      | false, true => -((y⁻¹ : Rˣ) : R)
      | false, false => 1 - ((x⁻¹ : Rˣ) : R)
  else 0

/-- Sawollek's polynomial `Z_D(x, y) = (-1)^{w(D)} det (M - P)` at units `x`, `y` of a commutative
ring, for a diagram `D` each of whose components meets a classical crossing, so that the edges
between classical crossings make up all of it.  It is extended by `0` to the diagrams without
classical crossings and to those with a component that meets none; only so is it an invariant
of virtual links up to powers of `x`.

See more: sawollek-alexander-conway-polynomials p.4
Convention: half-edges + leave, the strands running down, P takes + to - as the p.5 example requires; the domain of the formula is D whose graph is n vertices and 2n edges, so each component meets a classical crossing; outside it Z_D = 0, as a disjoint circle gives and as the invariance on p.4 forces. -/
def sawollekPolynomial (x y : Rˣ) : R :=
  if X.numCrossingFreeComponents = 0 ∧ 0 < X.numClassical then
    (((-1 : Rˣ) ^ X.writhe : Rˣ) : R) * (X.blockMatrix x y - X.joinMatrix).det
  else 0

/-- The virtual link of `X` is classical: it has a diagram without virtual crossings.

See more: boden-chrisman-virtual-concordance-generalized p.5
See more: standard textbooks
Convention: classical is a property of the virtual link, not of the given diagram: some diagram equivalent to it by the extended Reidemeister moves has no virtual crossing. -/
def IsClassical : Prop :=
  ∃ Y, X.Equivalent Y ∧ ∀ c, Y.isVirtual c = false

end OrientedDiagram

end Virtual
