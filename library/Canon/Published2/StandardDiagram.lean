/-
Standard planar diagrams of the first knots and links.
-/
import Canon.Braid.ClosureDiagram

/-!
# Standard diagrams of small knots and links

The diagrams with which the first knots and links are drawn in the literature, as codes
`Diagram.PD`.  The trivial links have diagrams without crossings.  The others are closures of
braids on two or three strands, drawn by `Braid.closureDiagram`.

## Main definitions

* `Published2.StandardDiagram.unlink k`, `Published2.StandardDiagram.empty`,
  `Published2.StandardDiagram.unknot`: disjoint circles.
* `Published2.StandardDiagram.hopf`, with its orientation `hopfOrientation`: the Hopf link.
* `Published2.StandardDiagram.trefoilLeft`, with its orientation `trefoilLeftOrientation`: the
  left-handed trefoil.
* `Published2.StandardDiagram.whitehead`: the Whitehead link.
* `Published2.StandardDiagram.knot819`: the knot `8_19`.
-/

open Diagram

namespace Published2.StandardDiagram

/-- The standard diagram of the trivial link with `k` components, the unlink: `k` disjoint circles
in the plane without crossings.

See more: cdm-vassiliev-book p.20 -/
def unlink (k : ℕ) : PD where
  numCrossings := 0
  edge d := d
  edge_edge _ := rfl
  edge_ne d := d.1.elim0
  isOver _ := false
  isOver_rot c := c.elim0
  loops := k

/-- The diagram of the empty link: it has no components and no crossings.

See more: standard textbooks -/
def empty : PD := unlink 0

/-- The standard diagram of the unknot: one circle in the plane without crossings.

See more: cdm-vassiliev-book p.20 -/
def unknot : PD := unlink 1

/-- The standard diagram of the Hopf link, with two crossings: the closure of the square `σ₁²` of
the generator of the braid group on two strands.

See more: cdm-vassiliev-book p.20 -/
def hopf : PD := Braid.closureDiagram (n := 2) [(0, true), (0, true)]

/-- The orientation of the standard diagram of the Hopf link in which both components run along
the braid.  Both crossings are positive, so that this is the positive Hopf link, whose components
have linking number `1`.

See more: standard textbooks -/
def hopfOrientation : hopf.Orientation := Braid.closureOrientation _

/-- The standard diagram of the left-handed trefoil, with three crossings: the closure of the cube
`σ₁⁻³` of the inverse of the generator of the braid group on two strands.

See more: cdm-vassiliev-book p.20 -/
def trefoilLeft : PD := Braid.closureDiagram (n := 2) [(0, false), (0, false), (0, false)]

/-- The orientation of the standard diagram of the left-handed trefoil along the braid.  All three
crossings are negative.

See more: standard textbooks -/
def trefoilLeftOrientation : trefoilLeft.Orientation := Braid.closureOrientation _

/-- The standard diagram of the Whitehead link, with five alternating crossings: the closure of the
braid `σ₁ σ₂⁻¹ σ₁ σ₂⁻²` on three strands.

See more: cdm-vassiliev-book p.20
Convention: of the two mirror images of the Whitehead link, which are not isotopic, this is the one whose diagram with five crossings has writhe -1, for every orientation. -/
def whitehead : PD :=
  Braid.closureDiagram (n := 3) [(0, true), (1, false), (0, true), (1, false), (1, false)]

/-- The standard diagram of the knot `8_19`, the torus knot of type `(3, 4)`, with eight positive
crossings: the closure of the braid `σ₁³ σ₂² σ₁² σ₂` on three strands.

See more: purcell-hyperbolic-knot-theory p.37
See more: ors-odd-khovanov-homology p.17
Convention: the knot tables do not tell a knot from its mirror image; this is the diagram with positive crossings, that of the positive torus knot. -/
def knot819 : PD :=
  Braid.closureDiagram (n := 3) [(0, true), (0, true), (0, true), (1, true), (1, true), (0, true),
    (0, true), (1, true)]

end Published2.StandardDiagram
