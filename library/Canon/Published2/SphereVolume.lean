import Canon.Manifold.HodgeStar
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The volume form of the sphere

The volume form of the unit sphere is the interior product of the volume form of the ambient space
with the radial vector field.
-/

open Metric Module
open scoped Manifold

noncomputable section

namespace Published2.SphereVolume

/-- The **volume form** of the unit sphere in an oriented Euclidean space `E` of dimension `n + 1`.
On tangent vectors `v₁, …, vₙ` at the point `p` its value is the oriented volume of the
parallelepiped spanned by `p, v₁, …, vₙ`.

See more: standard notion (volume form of the sphere)
Convention: the sphere is oriented as the boundary of the ball, the outward normal vector first. -/
def volumeForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)] (o : Orientation ℝ E (Fin (n + 1)))
    (p : sphere (0 : E) 1) : TangentSpace (𝓡 n) p [⋀^Fin n]→L[ℝ] ℝ :=
  ((o.volumeFormL rfl).curryLeft (p : E)).compContinuousLinearMap
    (mvfderiv (𝓡 n) (Subtype.val : sphere (0 : E) 1 → E) p)

end Published2.SphereVolume
