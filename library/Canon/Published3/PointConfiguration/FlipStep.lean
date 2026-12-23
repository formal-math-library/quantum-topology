/-
Triangulations of a point configuration that are connected by a flip.
-/
import Canon.Published3.Geometry.RegularFlip
import Canon.Published3.PointConfiguration.Flip

/-!
# Triangulations connected by a flip

The triangulations of the vertices of a convex polyhedron that is inscribed in a sphere are
connected by flips of two kinds. A 2–3 flip exchanges two tetrahedra with a common triangle for
three with a common edge, and a 2–2 flip exchanges the diagonal of a flat quadrilateral.

## Main definitions

* `Published3.PointConfiguration.IsTriangulation p A T`: triangulations, given by labels.
* `Published3.PointConfiguration.IsFlipStep p A T T'`: the triangulations `T` and `T'` are connected
  by a flip.
-/

namespace Published3.PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The sets in `T` are the label sets of the simplices of a **triangulation** of the configuration
of the points `p j`, `j ∈ A`. When several labels belong to the same point, the simplices have at
most one of them.

See more: ghrs-1-efficient-triangulations p.34
Convention: `T` consists of the simplices of the dimension of the configuration, their faces being understood; `A` is finite in the source, and any set here. -/
def IsTriangulation (p : J → E) (A : Set J) (T : Set (Set J)) : Prop :=
  Set.InjOn p (⋃₀ T) ∧ (∀ C ∈ T, C ⊆ A) ∧ RegularFlip.IsTriangulation (p '' A) (Set.image p '' T)

/-- The triangulations `T` and `T'` of the configuration of the points `p j`, `j ∈ A`, are
**connected by a flip**: one of them arises from the other by a 2–3 flip or by a 2–2 flip. When the
points are the vertices of a convex polyhedron in space that is inscribed in a sphere, there are no
other flips, and these pairs are the edges of the flip graph.

See more: ghrs-1-efficient-triangulations p.37
Convention: the points may lie in a space of any dimension; a cone over the configuration, in a space of one dimension more, is triangulated by the cones over the simplices, with the same flips. -/
def IsFlipStep (p : J → E) (A : Set J) (T T' : Set (Set J)) : Prop :=
  IsTriangulation p A T ∧ IsTriangulation p A T' ∧
    (IsTwoThreeFlip p T T' ∨ IsTwoThreeFlip p T' T ∨ IsTwoTwoFlip p T T')

end Published3.PointConfiguration
