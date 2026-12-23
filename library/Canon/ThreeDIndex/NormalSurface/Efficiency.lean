/-
0-efficient and 1-efficient ideal triangulations.
-/
import Canon.Manifold3.TwoSided
import Canon.Surface.Nonorientable
import Canon.Surface.ProjectivePlane
import Canon.ThreeDIndex.NormalSurface.Embedded

/-!
# Efficient ideal triangulations

An ideal triangulation of a 3-manifold `M` is efficient when `M` contains no closed normal surface
of the simplest topological types except those that cannot be avoided, the links of the ideal
vertices.

## Main definitions

* `ComparisonTheorems.NormalEfficiency.IsZeroEfficient T`: no normal spheres and projective planes.
* `ComparisonTheorems.NormalEfficiency.IsOneEfficient T`: in addition no normal Klein bottles, and no
  normal tori except the links of ideal vertices.
-/

namespace ComparisonTheorems.NormalEfficiency

open TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The ideal triangulation `T` of `M` is **0-efficient**: no normal surface embedded in `M` is a
2-sphere or a one-sided projective plane.

See more: ghrs-1-efficient-triangulations p.8
Convention: the manifolds of the source are orientable; the same condition is stated for every triangulation. -/
def IsZeroEfficient : Prop :=
  ∀ S : Set M, IsNormalSurface T S →
    ¬Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬(Surface.IsProjectivePlane S ∧ ¬Manifold3.IsTwoSided S)

/-- The ideal triangulation `T` of `M` is **1-efficient**: it is 0-efficient, every normal torus
embedded in `M` is vertex-linking, and no normal surface embedded in `M` is a one-sided Klein
bottle.

See more: ghrs-1-efficient-triangulations p.8
Convention: the manifolds of the source are orientable; the same condition is stated for every triangulation. -/
def IsOneEfficient : Prop :=
  IsZeroEfficient T ∧ ∀ S : Set M, IsNormalSurface T S →
    (Nonempty (S ≃ₜ Circle × Circle) → IsVertexLinking T S) ∧
      ¬(Surface.IsNonorientableOfGenus S 2 ∧ ¬Manifold3.IsTwoSided S)

end ComparisonTheorems.NormalEfficiency
