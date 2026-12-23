/-
Conway mutation of plane diagrams of links.
-/
import Canon.Diagram.Projection
import Canon.Knot.ConwayMutation

/-!
# Conway mutation of a link diagram in a disc

A circle in the plane crosses a diagram transversally at four ordinary points.  In coordinates in
which the disc bounded by it is the unit disc and the four points are `(±1/√2, ±1/√2)`, the tangle
in the disc is turned by a half turn of space about a coordinate axis and projected back.  A turn
about one of the two axes in the plane turns the tangle over, so the branch that was below comes
above at each crossing of the disc.

## Main definitions

* `StandardForms.OddMutation.IsMutationAlong D D' φ a`: the diagram `D'` is `D` with the tangle in
  the disc `φ '' closedBall 0 1` turned by the half turn about the `a`-th axis.
-/

open scoped ContDiff
open Metric Diagram

noncomputable section

namespace StandardForms.OddMutation

/-- The map of the plane under a half turn of space about the `a`-th coordinate axis: a point of
the plane at height zero is turned and projected back. -/
def planeTurn (a : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vertProj (Knot.halfTurn a !₂[x 0, x 1, 0])

/-- The four points `(±1/√2, ±1/√2)` of the unit circle. -/
def discPoints : Set (EuclideanSpace ℝ (Fin 2)) := vertProj '' Knot.mutationPoints

/-- The oriented plane diagram `D'` is the Conway mutation of the oriented plane diagram `D` in
the closed disc `B = φ '' closedBall 0 1` about the `a`-th axis.  The map `φ` puts coordinates on
a neighbourhood of `B`: it is a smooth injective immersion of the plane.  Near the circle `∂B` the
diagram `D` consists, in these coordinates, of the radial segments through the four points
`(±1/√2, ±1/√2)`; so it meets `∂B` transversally in exactly these points, and none of them is a
crossing, for two branches along one segment would be tangent.

Outside the open disc `D'` has the points, the directed branches and the overcrossings of `D`.  In
the closed disc its points are the turned points of `D`; one sign `ε` says whether all its
branches there have the carried direction (`ε = 1`) or the opposite one (`ε = -1`), and the four
points, which are common to both parts, leave just the sign that fits there.  A crossing in the
disc keeps the branch above for the turn about the axis normal to the plane (`a = 2`) and gets the
other branch above for the two turns about axes in the plane, which reverse the height.

The components of `D'` may be numbered and parametrized in any way, and their number is not
prescribed.  The coordinates may reverse the orientation of the plane, which commutes with the
three turns.

See more: bloom-odd-khovanov-homology p.1
See more: przytycki-search-different-links p.4
Convention: smooth category: the disc is smoothly embedded, its coordinates extended to an injective immersion φ of the plane in which the diagram is radial near the circle (any other disc and identification give this up to plane isotopy); any of the three axes. -/
structure IsMutationAlong {n n' : ℕ} (D : PlaneDiagram n) (D' : PlaneDiagram n')
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (a : Fin 3) : Prop where
  /-- The coordinates are smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- The coordinates are injective. -/
  injective : Function.Injective φ
  /-- The differential of the coordinates is everywhere injective. -/
  fderiv_injective : ∀ x, Function.Injective (fderiv ℝ φ x)
  /-- Near the circle the diagram consists of four radial segments through the four points. -/
  radial : ∃ δ > 0, ∀ x : EuclideanSpace ℝ (Fin 2), |‖x‖ - 1| < δ →
    (φ x ∈ ⋃ i, Set.range (D i) ↔ ∃ p ∈ discPoints, x = ‖x‖ • p)
  /-- Outside the open disc the two diagrams have the same points. -/
  image_outside : ∀ q ∉ φ '' ball 0 1,
    (q ∈ ⋃ j, Set.range (D' j) ↔ q ∈ ⋃ i, Set.range (D i))
  /-- In the closed disc the points of `D'` are the turned points of `D`. -/
  image_inside : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (φ (planeTurn a x) ∈ ⋃ j, Set.range (D' j) ↔ φ x ∈ ⋃ i, Set.range (D i))
  /-- Outside the open disc every branch is kept, with its direction and its height at crossings. -/
  branch_outside : ∀ i t, D i t ∉ φ '' ball 0 1 → ∃ j s, ∃ c : ℝ, 0 < c ∧
    D' j s = D i t ∧ deriv (D' j) s = c • deriv (D i) t ∧ (D'.IsOver j s ↔ D.IsOver i t)
  /-- In the closed disc every branch is turned, its direction carried or everywhere reversed, and
  the branches over and under at a crossing are exchanged by the turns about axes in the plane. -/
  branch_inside : ∃ ε : ℤˣ, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    ∀ i t, ∀ w : EuclideanSpace ℝ (Fin 2), D i t = φ x → fderiv ℝ φ x w = deriv (D i) t →
      ∃ j s, ∃ c : ℝ, 0 < c ∧ D' j s = φ (planeTurn a x) ∧
        deriv (D' j) s = (((ε : ℤ) : ℝ) * c) • fderiv ℝ φ (planeTurn a x) (planeTurn a w) ∧
        (D'.IsOver j s ↔ D i t ∈ D.crossings ∧ (D.IsOver i t ↔ a = 2))

end StandardForms.OddMutation
