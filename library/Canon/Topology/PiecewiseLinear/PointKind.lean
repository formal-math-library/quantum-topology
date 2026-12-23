/-
Models of the points of simple polyhedra in the piecewise linear category.
-/
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Local models in the piecewise linear category

The two models at the boundary points of a simple polyhedron, and what it is for a point of a
polyhedron to be modelled on the origin of a model by a PL embedding.

## Main definitions

* `SpineModel.halfDisc`, `SpineModel.tripleLineEnd`: the two models at boundary points.
* `Geometry.SimplicialComplex.IsPLPointOfKind`: a point modelled on the origin of a model.
-/

noncomputable section

namespace SpineModel

open Set Topology

/-- The model of a boundary point on a surface: the half `0 ≤ x 0` of the square, a copy of
`[0, 1] × [-1, 1]` with `(0, 0)` at `0`. -/
def halfDisc : Set (Fin 3 → ℝ) :=
  {x ∈ disc | 0 ≤ x 0}

/-- The model of the end of a triple line: the half `0 ≤ x 0` of the triple line model, a copy of
the product of the cone over three points with `[0, 1]`. -/
def tripleLineEnd : Set (Fin 3 → ℝ) :=
  {x ∈ tripleLine | 0 ≤ x 0}

end SpineModel

namespace Geometry.SimplicialComplex

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The point `x` of `X` is modelled on the point `0` of `m`: a PL embedding of `m` in `X` takes
`0` to `x` and `m` onto a neighbourhood of `x` in `X`. -/
def IsPLPointOfKind (X : Set E) (m : Set (Fin 3 → ℝ)) (x : E) : Prop :=
  ∃ f : (Fin 3 → ℝ) → E, IsPLEmbeddingOn m f ∧ f 0 = x ∧ f '' m ⊆ X ∧ f '' m ∈ 𝓝[X] x

end Geometry.SimplicialComplex
