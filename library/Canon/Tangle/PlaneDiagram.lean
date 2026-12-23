/-
The plane diagram of a tangle in generic position, after Khovanov, A functor-valued invariant of
tangles, §3.1.
-/
import Canon.Tangle.Diagram

/-!
# The plane diagram of a tangle

A tangle in the box `[0, w] × [-1, 1] × [0, h]` is projected along the `y`-axis to the
`(x, z)`-plane.  When the projection is generic, the image is a curve in the plane with finitely
many transversal double points, over each of which lie two points of the tangle.  The plane
diagram of the tangle is this image together with the crossing data, which tell for each double
point which of the two points of the tangle over it has the smaller `y`-coordinate and which the
larger.

## Main definitions

* `TangleB.planeDiagram T hT`: the plane diagram of the tangle `T`, whose projection is generic.

Isotopy of plane diagrams is `TangleB.DiagramIsotopic`.
-/

open Set

namespace TangleB

variable {m n : ℕ}

/-- The plane diagram of the tangle `T`, whose projection to the `(x, z)`-plane is generic: the
image of `T` under the projection `(x, y, z) ↦ (x, z)` together with its crossing data.

The crossing data tell, for each double point `c` of the image, which of the two points of `T`
over `c` has the smaller `y`-coordinate and which has the larger.  The two points lie on two
branches of the image through `c`, which have different tangent lines there, a generic projection
having no tangencies; so the points are told apart by tangent vectors of their branches.  The
crossing data are the set of the triples `(c, v, v')` such that `v` is a non-zero tangent vector
at `c` of the branch through the point with the smaller `y`-coordinate, and `v'` one of the branch
through the point with the larger `y`-coordinate.

The tangent vectors are the non-zero multiples of the projected velocities of the
parametrisation of `T`, so the plane diagram depends only on the image of `T` in its box, and not
on the parametrisation or on the directions of the components.

See more: khovanov-functor-valued-tangles p.27
See more: khovanov-functor-valued-tangles p.27
Convention: the crossing data are kept in the plane: the two points of the tangle over a double point are told apart by the tangent lines of their branches of the image; a triple `(c, v, v')` lists the double point, a tangent vector at the point with the smaller `y` and one at that with the larger `y`. -/
def planeDiagram (T : TangleB m n) (_hT : T.HasGenericProjection) :
    Set (ℝ × ℝ) × Set ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  (proj '' T.carrier,
    {d | ∃ j ∈ T.jets, ∃ j' ∈ T.jets, InFront j.1 j'.1 ∧ d.1 = proj j.1 ∧
      (∃ r : ℝ, r ≠ 0 ∧ d.2.1 = r • proj j.2) ∧
        ∃ r : ℝ, r ≠ 0 ∧ d.2.2 = r • proj j'.2})

end TangleB
