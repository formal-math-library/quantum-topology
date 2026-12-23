/-
The closed curve along one component of the oriented link drawn by a planar grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The closed curve along a component of a grid diagram

A planar grid diagram `G`, placed in the plane with squares of edge length one, is the picture of
an oriented link.  In each column a vertical segment runs from the `X` to the `O`, in each row a
horizontal segment runs from the `O` to the `X`, and where two segments meet the vertical one
passes over the horizontal one.

## Main definitions

* `Published5.GridDiagram.corner G i m`: the centres of the decorated squares that the component
  of column `i` runs through, in their order.
* `Published5.GridDiagram.componentCurve G i`: the closed curve in space, of period one, that runs
  once along the component of column `i`.
-/

namespace Published5

namespace GridDiagram

variable {n : ℕ}

/-- The corner number `m` of the component of the column `i` in the picture of the grid diagram
`G`.  With `j` the `q`-th column after `i` along the link, the corner number `2q` is the centre of
the square that carries the `X` of column `j`, and the corner number `2q + 1` is the centre of the
square that carries the `O` of column `j`. -/
noncomputable def corner (G : Grid.Diagram n) (i : Fin n) (m : ℤ) : ℝ × ℝ :=
  (((G.next ^ (m / 2)) i : ℕ) + 1 / 2,
    ((if Even m then G.X else G.O) ((G.next ^ (m / 2)) i) : ℕ) + 1 / 2)

/-- The closed curve in space that runs once along the component of the column `i` in the picture
of the planar grid diagram `G`, in the direction of the link, with period one.

Let `p` be the number of columns on this component, which then consists of `p` vertical and `p`
horizontal segments.  The curve starts at the `X` of column `i` and takes the time `1 / (2 p)` for
each segment: it runs from the `X` to the `O` in a column, then from this `O` to the `X` in the
same row, then from this `X` to the `O` in the new column, and so on.  It stays above the plane of
the picture along the vertical segments and below it along the horizontal ones, so that at every
crossing the vertical segment is the overpass, and it meets the plane in the corners only.

See more: most-combinatorial-link-floer p.1
See more: manolescu-ozsvath-sarkar-combinatorial p.2
Convention: the picture lies in the plane of the first two coordinates, seen from the side of the positive third one; the height is a sine with one arch for each segment, and along each segment the shadow in the plane moves by Mathlib's smooth transition, at rest at both ends, which makes the curve smooth. -/
noncomputable def componentCurve (G : Grid.Diagram n) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := 2 * Function.minimalPeriod G.next i * t
  let P := AffineMap.lineMap (corner G i ⌊s⌋) (corner G i (⌊s⌋ + 1))
    (Real.smoothTransition (Int.fract s))
  !₂[P.1, P.2, Real.sin (Real.pi * s)]

end GridDiagram

end Published5
