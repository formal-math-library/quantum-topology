import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Triangulations of vector configurations

A vector configuration is a family of labelled vectors. A triangulation cuts the cone that they
span into simplicial cones spanned by some of the vectors, which meet along common faces.

A cell is recorded by the set of the labels of its vectors, so the empty set stands for the apex.
-/

namespace Published2.VectorConfiguration

variable {J V : Type*} (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

/-- The set `T` of cells is a **triangulation** of the configuration of the vectors `v j` with
labels `j` in `A`: there are finitely many cells, the vectors of each cell are linearly independent,
every subset of a cell is a cell, the cones over the cells cover the cone over `A`, and the cones
over two cells meet in the cone over their common labels.

See more: standard textbooks
Convention: cells of all dimensions belong to the triangulation, the empty one included; not every vector has to be used; the label set may be infinite as long as there are finitely many cells. -/
structure IsTriangulation (v : J → V) (A : Set J) (T : Set (Finset J)) : Prop where
  finite : T.Finite
  subset : ∀ C ∈ T, (C : Set J) ⊆ A
  linearIndepOn : ∀ C ∈ T, LinearIndepOn 𝕜 v (C : Set J)
  mem_of_subset : ∀ C ∈ T, ∀ D ⊆ C, D ∈ T
  cover : ∀ x ∈ PointedCone.hull 𝕜 (v '' A), ∃ C ∈ T, x ∈ PointedCone.hull 𝕜 (v '' C)
  inter : ∀ C ∈ T, ∀ D ∈ T, PointedCone.hull 𝕜 (v '' C) ⊓ PointedCone.hull 𝕜 (v '' D) ≤
    PointedCone.hull 𝕜 (v '' (C ∩ D : Set J))

variable {𝕜}

/-- The triangulation that a triangulation `T` of a vector configuration **induces on a face** `F`
of its cone: the cells whose vectors all lie in `F`.

See more: standard textbooks
Convention: meant for faces of the cone; it triangulates the configuration of the vectors in `F`. -/
def faceTrace (v : J → V) (T : Set (Finset J)) (F : PointedCone 𝕜 V) : Set (Finset J) :=
  {C ∈ T | ∀ j ∈ C, v j ∈ F}

end Published2.VectorConfiguration
