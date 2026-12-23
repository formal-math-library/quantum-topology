/-
The genus of the surface of a virtual link diagram, and the supporting genus of a virtual link.
-/
import Canon.Virtual.DiagramMoves

/-!
# The supporting genus

A virtual link diagram is a diagram on a closed oriented surface: a band neighbourhood of its
curves, the bands passing each other at virtual crossings, with a disc glued to every boundary
circle.  Every diagram on a surface without virtual crossings arises so, on a surface of genus at
least the one constructed here.  The supporting genus of a virtual link is the least genus over
all its diagrams.

## Main definitions

* `Virtual.LinkDiagram.genus`: the genus of the surface of a diagram.
* `Virtual.OrientedDiagram.supportingGenus`: the least genus of a surface that carries the link.
-/

namespace Virtual

namespace LinkDiagram

variable (D : LinkDiagram)

/-- The darts reached from `d` in at most `k` steps inside the surface of the diagram: along an
arc, to the next end round the square of a classical crossing, or straight on along the same band
at a virtual crossing.  No step leads from one band at a virtual crossing to the other. -/
def reach (d : D.code.Dart) : ℕ → Finset D.code.Dart
  | 0 => {d}
  | k + 1 => (reach d k).biUnion fun x =>
      {x, D.code.edge x, if D.isVirtual x.1 then D.code.opp x else D.code.rot x}

/-- The number of connected pieces of the surface of a diagram that contain a crossing of the
code.  Two curves that meet in virtual crossings alone are on different pieces. -/
def numPieces : ℕ :=
  (Finset.univ.image fun d => D.reach d (4 * D.code.numCrossings)).card

/-- The genus of the closed surface of a virtual link diagram, the sum over its connected pieces.
It is the least genus of a connected closed oriented surface that carries the diagram without its
virtual crossings (`Checks.isLeast_genus_realisation`, for a diagram that is not empty).  The
surface of the diagram is a band neighbourhood of the curves, with a square at each classical
crossing and bands passing each other at virtual crossings, with a disc glued to every boundary
circle; so `2 - 2 g = V - 2 V + F` for a piece with `V` classical crossings and `F` boundary
circles, and `2 g` totals the classical crossings plus twice the pieces minus the boundary circles,
a total that is even and never negative.

See more: carter-kamada-saito-stable-equivalence p.9
See more: dye-kauffman-virtual-crossing-number p.11
Convention: a disconnected surface has the sum of the genera of its pieces, which is the genus of their connected sum; bands that meet in virtual crossings alone are on different pieces; a curve without crossings lies on a sphere and adds nothing. -/
def genus : ℕ :=
  (D.numClassical + 2 * D.numPieces - Diagram.numCycles D.nextCorner) / 2

end LinkDiagram

/-- The minimal genus `g(K)` of the virtual link of `X`: the least genus of a surface in a
representation of the link (`Checks.isLeast_genus_representation`, for a link that is not empty).
The representations of the link are the links in thickened surfaces that are stably equivalent to
one of them (`Checks.isLeast_genus_orientedStablyEquivalent`).  It is defined as the least genus,
over all diagrams of the same virtual link, of the surface of the diagram
(`Virtual.LinkDiagram.genus`).  It is an invariant of the link, also named the supporting genus of
the virtual link or its virtual genus; it is not the genus of the surface of the given diagram.  The
least genus of a connected closed oriented surface that contains a diagram of the link is the same
number (`Checks.isLeast_supportingGenus`).

See more: dye-kauffman-virtual-crossing-number p.11
Convention: a diagram on a surface is read as a virtual diagram with the same classical crossings, drawn on the capped band neighbourhood of its curves; authors who keep the words supporting genus for one diagram call this minimum the ground genus. -/
noncomputable def OrientedDiagram.supportingGenus (X : OrientedDiagram) : ℕ :=
  sInf {g | ∃ Y, X.Equivalent Y ∧ Y.genus = g}

end Virtual
