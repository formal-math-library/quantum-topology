/-
Quandle colourings of broken surface diagrams and the state sum over their triple points.
-/
import Canon.SurfaceKnot.Projection
import Canon.Algebra.Quandle.Cocycle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Colourings and state sums of broken surface diagrams

The diagram of a surface-knot is its projection, broken along the under points; the sheets are
the connected components of the complement of the under points.  A colouring gives each sheet an
element of a quandle, and a function of three colours gives a weight to each triple point.

## Main definitions

* `SurfaceKnot.Colouring`: colourings by a quandle.
* `SurfaceKnot.TriplePoint`: triple points, with their top, middle and bottom.
* `SurfaceKnot.stateSum`: the state sum.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Quandles Filter

noncomputable section

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- The point at the coordinates `s • v` from `a` in the chart at `a`. -/
def nearby (a : M) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : M :=
  (extChartAt (𝓡 2) a).symm (extChartAt (𝓡 2) a a + s • v)

/-- A colouring of the broken surface diagram of `K` by the quandle `X`.  It gives each sheet one
colour.  An under point carries the colour of the piece next to it that lies on the negative side
of every sheet above it.  Along a double curve, if `x` is the colour of the under sheet on the
negative side of the over sheet and `y` that of the over sheet, the under sheet on the positive
side has the colour `x * y`, that is `y ◃ x`.

See more: cjkls-quandle-cohomology-state p.9
See more: kamada-knot-invariants-derived p.8
Convention: colours are recorded at the points of the surface, an under point getting the colour of its piece on the negative sides of the sheets above; pieces next to a point are reached along short straight segments in the chart there. -/
@[ext]
structure Colouring (K : SurfaceKnot M) (X : Type*) [Quandle X] where
  /-- The colour at a point. -/
  colour : M → X
  /-- A sheet has one colour. -/
  colour_sheet : ∀ a ∉ K.underPoints, ∀ b ∈ connectedComponentIn K.underPointsᶜ a,
    colour b = colour a
  /-- An under point has the colour of the piece on the negative sides of the sheets above. -/
  colour_negative : ∀ a ∈ K.underPoints, ∀ v,
    (∀ b ∈ K.overPoints a, ⟪K.normal b, K.shadowDeriv a v⟫ < 0) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), colour (nearby a v s) = colour a
  /-- The rule along a double curve. -/
  colour_positive : ∀ a b, K.overPoints a = {b} → ∀ v,
    0 < ⟪K.normal b, K.shadowDeriv a v⟫ →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), colour (nearby a v s) = colour b ◃ colour a

/-- A triple point of the projection: the three points of the surface over it, in the order of
their heights, and no others.

See more: cjkls-quandle-cohomology-state p.10 -/
@[ext]
structure TriplePoint (K : SurfaceKnot M) where
  /-- The point on the bottom sheet. -/
  bottom : M
  /-- The point on the middle sheet. -/
  middle : M
  /-- The point on the top sheet. -/
  top : M
  /-- The middle point is over the bottom one. -/
  middle_mem : middle ∈ K.overPoints bottom
  /-- The top point is over the middle one. -/
  top_mem : top ∈ K.overPoints middle
  /-- There is no further point over the same point of `ℝ³`. -/
  eq_or : ∀ d, K.shadow d = K.shadow bottom → d = bottom ∨ d = middle ∨ d = top

variable {K : SurfaceKnot M}

/-- The sign of a triple point: positive when the normals of the top, middle and bottom sheets, in
this order, make a positive frame of `ℝ³`, negative when they make a negative one.

See more: cjkls-quandle-cohomology-state p.10
Convention: where the projection is generic the normals are independent and the sign is `1` or `-1`, as in the source; a degenerate triple point, outside the source's domain, gets the default `0`. -/
def TriplePoint.sign (τ : K.TriplePoint) : ℤ :=
  (SignType.sign (Matrix.of ![⇑(K.normal τ.top), ⇑(K.normal τ.middle),
    ⇑(K.normal τ.bottom)]).det : ℤ)

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- The weight of a triple point in a colouring: `θ` at the colours of the bottom, middle and top
sheets that bound the octant from which all three normals point away, raised to the sign of the
triple point.  The colours recorded at the three points are the colours of these pieces.

See more: cjkls-quandle-cohomology-state p.10
See more: kamada-knot-invariants-derived p.9 -/
def Colouring.weight (θ : X → X → X → G) (C : K.Colouring X) (τ : K.TriplePoint) : G :=
  θ (C.colour τ.bottom) (C.colour τ.middle) (C.colour τ.top) ^ τ.sign

/-- The state sum `Φ_θ` of the diagram of `K`: the sum in `ℤ[G]`, over the colourings, of the
product of the weights of the triple points.

See more: cjkls-quandle-cohomology-state p.10
See more: kamada-knot-invariants-derived p.9
Convention: for a generic projection and a finite quandle both the sum and the product are finite; otherwise an infinite sum counts as zero and an infinite product as one. -/
def stateSum (K : SurfaceKnot M) (θ : X → X → X → G) : MonoidAlgebra ℤ G :=
  ∑ᶠ C : K.Colouring X, MonoidAlgebra.single (∏ᶠ τ : K.TriplePoint, C.weight θ τ) 1

end SurfaceKnot
