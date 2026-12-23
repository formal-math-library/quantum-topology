import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.Geometry.Convex.Cone.Face.Basic

/-!
# Faces of a polyhedral cone seen from a point

Finitely many linear inequalities `0 ≤ a i x` cut out a polyhedral cone. A face of the cone is
visible from a point if it lies on a hyperplane `a i x = 0` that separates the point from the cone,
and it belongs to the horizon if it also lies on one that has the point and the cone on the same
side.

For the cone over a polytope this is the picture of the polytope and a point next to it: the faces
of the cone other than the cone itself and its vertex are the cones over the nonempty proper faces
of the polytope.
-/

namespace Published2.ConeFace

variable {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- The **polyhedral cone** cut out by the linear inequalities `0 ≤ a i x`.

See more: standard textbooks
Convention: the family of inequalities may be infinite; it is finite for a polyhedral cone. -/
def polyhedralCone (a : ι → Module.Dual 𝕜 E) : PointedCone 𝕜 E :=
  PointedCone.dual .id (Set.range a)

/-- The **nontrivial faces** of the polyhedral cone cut out by the inequalities `0 ≤ a i x`: its
faces other than the whole cone and its lineality space, which is the least face, and is the vertex
if the cone contains no line.

See more: standard textbooks
Convention: the inequalities may be redundant; a face of a cone is a cone, so it is never empty, and the vertex stands for the empty face of a polytope. -/
def nontrivialFaces (a : ι → Module.Dual 𝕜 E) : Set (PointedCone 𝕜 E) :=
  {F | F.IsFaceOf (polyhedralCone a) ∧ F ≠ polyhedralCone a ∧ F ≠ (polyhedralCone a).lineal}

/-- The nontrivial faces of a polyhedral cone that are **visible** from the point `p`: those that
lie on a hyperplane `a i x = 0` with `a i p < 0`, so that `p` violates an inequality that is tight
on the face.

See more: standard textbooks -/
def visibleFaces (a : ι → Module.Dual 𝕜 E) (p : E) : Set (PointedCone 𝕜 E) :=
  {F ∈ nontrivialFaces a | ∃ i, (∀ x ∈ F, a i x = 0) ∧ a i p < 0}

/-- The **horizon** of a polyhedral cone seen from the point `p`: the nontrivial faces that lie on
a hyperplane `a i x = 0` with `a i p < 0` and also on one with `0 < a i p`.

See more: standard textbooks
Convention: a hyperplane `a i x = 0` through `p` counts for neither; so the lines from `p` to the inner points of a face on the horizon touch the cone in one point. -/
def horizonFaces (a : ι → Module.Dual 𝕜 E) (p : E) : Set (PointedCone 𝕜 E) :=
  {F ∈ visibleFaces a p | ∃ i, (∀ x ∈ F, a i x = 0) ∧ 0 < a i p}

end Published2.ConeFace
