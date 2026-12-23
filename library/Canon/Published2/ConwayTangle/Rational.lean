/-
Rational tangles and their sums, as tangles in space.
-/
import Canon.Knot.TwoBridgeLink
import Canon.Published2.ConwayTangle.Row
import Canon.Tangle.Isotopy
import Canon.Tangle.Presents
import Canon.Tangle.UnorientedTangle

/-!
# Rational tangles and Montesinos tangles

A rational tangle is drawn by bands of crossings that are alternately horizontal and vertical.  The
numbers of crossings in the bands are the entries of a continued fraction, and the value of this
continued fraction, a rational number or `∞`, is the slope of the tangle.  A Montesinos tangle is a
sum of rational tangles.

Here a tangle lies in space, between the planes `z = 0` and `z = 1`, with the end points SW and SE
on the bottom plane and NW and NE on the top plane, and its diagram is its projection to the
`(x, z)`-plane.

## Main definitions

* `Published2.ConwayTangle.IsRational p q T`: the tangle `T` is the rational tangle of slope
  `p / q`.
* `Published2.ConwayTangle.IsMontesinos x T`: the tangle `T` is the sum of the rational tangles of
  the slopes `p₁ / q₁, …, pᵣ / qᵣ` for a list `x` of pairs `(pᵢ, qᵢ)`.
-/

namespace Published2.ConwayTangle

open Diagram

/-- The code `P` is a diagram of the tangle `T`, as an unoriented tangle and up to isotopy: for some
directions of its strands it is the code of the plane diagram of a tangle with the end points SW,
SE, NW and NE that is isotopic to `T`. -/
private def IsDiagramOf (P : TangleB.PD 2 2) {c : ℕ} (T : TangleB 2 c) : Prop :=
  ∃ (o : P.Orientation) (S : TangleB 2 c), S.IsTangleOfType 1 1 ∧ P.Presents o S ∧ S.IsotopicB T

/-- The tangle `T`, which has two arcs and no closed components, is as an unoriented tangle the
**rational tangle of slope `p / q`**: the integers `p` and `q` are coprime, and the diagram of some
continued fraction with the value `p / q` is a diagram of a tangle isotopic to `T`.  The slope
`1 / 0` is `∞`.

See more: tuzun-sikora-jones-unknot p.3
See more: fkp-guts-surfaces-colored p.116
Convention: the four ends are the end points SW, SE on the bottom plane and NW, NE on the top plane; the tangle of slope `1` has a single crossing, whose overcrossing strand has positive slope; isotopic tangles may lie in boxes of different widths. -/
def IsRational (p q : ℤ) (T : TangleB 2 0) : Prop :=
  IsCoprime p q ∧ ∃ a : List ℤ, HasValue a p q ∧ IsDiagramOf (rationalTangle a) T

/-- The tangle `T`, which has two arcs and any number of closed components, is as an unoriented
tangle the **Montesinos tangle** `T₁ + ⋯ + Tᵣ`, the sum of the rational tangles `Tᵢ` of the slopes
`pᵢ / qᵢ` for a list of pairs `(pᵢ, qᵢ)` of coprime integers: the row of the diagrams of some
continued fractions with these values is a diagram of a tangle isotopic to `T`.  The slope `1 / 0`
is `∞`.

See more: fkp-guts-surfaces-colored p.116
Convention: integral slopes are allowed, where the source leaves them out to avoid trivial sums; the sum of no tangles is the tangle of slope `0`. -/
def IsMontesinos (x : List (ℤ × ℤ)) {c : ℕ} (T : TangleB 2 c) : Prop :=
  (∀ s ∈ x, IsCoprime s.1 s.2) ∧
    ∃ a : List (List ℤ), List.Forall₂ (fun a s => HasValue a s.1 s.2) a x ∧
      IsDiagramOf (row (a.map rationalTangle)) T

end Published2.ConwayTangle
