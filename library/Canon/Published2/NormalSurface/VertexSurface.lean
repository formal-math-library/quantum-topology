/-
Vertex surfaces: the normal surfaces on the extremal rays of the Haken normal cone.
-/
import Canon.NormalSurface.Normal
import Canon.Published2.NormalSurface.VertexSolution

/-!
# Vertex surfaces

The normal surfaces of a triangulated 3-manifold are recorded by their normal coordinates, integral
vectors in the Haken normal cone.  The vertex surfaces are those on the extremal rays of this cone.
Many algorithms of 3-manifold topology look for a surface, for instance an essential disc, among the
finitely many vertex surfaces with least coordinates.

## Main definitions

* `Published2.NormalSurface.IsVertexSurface T S`: `S` is a vertex surface of the triangulation `T`.
-/

namespace Published2.NormalSurface

open _root_.NormalSurface (IsNormal coordinates hakenCone)

variable {X : Type*} [TopologicalSpace X]

/-- The subset `S` of the 3-manifold `X` with the triangulation `T` is a **vertex surface**: a
normal surface whose normal coordinates lie on an extremal ray, a face of dimension one, of the
Haken normal cone.

See more: hass-lagarias-pippenger-complexity p.14
Convention: the empty surface, with the coordinates zero, is no vertex surface. -/
def IsVertexSurface (T : TriangulationB X) (S : Set X) : Prop :=
  IsNormal T S ∧ IsVertexSolution (hakenCone T.complex) (coordinates T S)

end Published2.NormalSurface
