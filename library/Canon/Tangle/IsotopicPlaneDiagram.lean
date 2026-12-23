import Canon.Tangle.Diagram

/-!
# Plane diagrams of tangles and their isotopies

A tangle in generic position is drawn by its plane diagram: its projection to the `(x, z)`-plane
together with the order of the `y`-coordinates of the two points of the tangle over each double
point.  `TangleB.HasIsotopicPlaneDiagram T T'` says that `T` and `T'` are in generic position and
that their plane diagrams are isotopic.
-/

namespace TangleB

/-- The tangles `T` and `T'` have plane diagrams, and these are isotopic.

The projection of a tangle is the map `(x, y, z) ↦ (x, z)`.  It is generic when it has no cusps,
no tangencies and no triple points; the plane diagram of the tangle is then its projection
together with the crossing data, the order of the `y`-coordinates of the two points of the tangle
over each double point.  Here both tangles have generic projections, they lie in the same box, and
a smooth one-parameter family of tangles, all of them with generic projections, leads from a
tangle with the image of `T` to a tangle with the image of `T'`: the plane diagrams of the members
of the family, which carry their crossing data along, form an isotopy between the two plane
diagrams.

Convention: a plane diagram is recorded by a tangle in generic position that projects to it, and the order of the `y`-coordinates at the double points is read off that tangle; the family is indexed by `ℝ`, run from parameter 0 to 1, and keeps the end points of the arcs fixed; parametrisations and orientations of the tangles are disregarded.

See more: khovanov-functor-valued-tangles p.27
See more: khovanov-functor-valued-tangles p.27 -/
def HasIsotopicPlaneDiagram {a c : ℕ} (T T' : TangleB a c) : Prop :=
  T.HasGenericProjection ∧ T'.HasGenericProjection ∧ T.DiagramIsotopic T'

end TangleB
