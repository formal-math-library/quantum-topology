/-
Barycentric coordinates with respect to the first barycentric subdivision.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Barycentric coordinates in the barycentric subdivision

A point of the polyhedron of a simplicial complex `K` on `V` is given by its barycentric
coordinates, a finitely supported function on `V`.  It also lies in the interior of one simplex of
the barycentric subdivision of `K`, whose corners are the barycentres of a chain of faces, and so
it has barycentric coordinates at these barycentres.

## Main definitions

* `Published2.BarycentricSubdivision.IsCoordinates`: a family of weights on the faces expresses a
  point by a simplex of the barycentric subdivision.
* `Published2.BarycentricSubdivision.coordinate`: the barycentric coordinate of a point at the
  barycentre of a face.
-/

namespace Published2.BarycentricSubdivision

open DefectTQFT

variable {V : Type*}

/-- The finitely supported family `c` consists of the barycentric coordinates of the point `x` with
respect to the first barycentric subdivision of the complex `K`: the faces with a nonzero weight
form a simplex of the subdivision, that is, a chain of faces of `K`, the weights are nonnegative
with sum one, and `x` is the combination with these weights of the barycentres of the faces.  Here
a vertex `v` of `K` is the basis vector of `V →₀ ℝ` at `v`.

See more: izmestiev-joswig-branched-coverings-triangulations p.31 -/
structure IsCoordinates (K : PreAbstractSimplicialComplex V) (x : V →₀ ℝ)
    (c : Finset V →₀ ℝ) : Prop where
  /-- The faces with a nonzero weight form a simplex of the subdivision. -/
  support_mem : c.support ∈ (barycentricSubdivision K).faces
  /-- The weights are nonnegative. -/
  nonneg : ∀ s, 0 ≤ c s
  /-- The weights have sum one. -/
  sum_eq_one : ∑ s ∈ c.support, c s = 1
  /-- The point is the combination of the barycentres with these weights. -/
  sum_smul_centroid : ∑ s ∈ c.support, c s • s.centroid ℝ (fun v => Finsupp.single v (1 : ℝ)) = x

open Classical in
/-- The barycentric coordinate of the point `x` of the polyhedron of `K` with respect to the vertex
of the first barycentric subdivision that belongs to the face `s`, the barycentre of `s`: when `x`
is written as a convex combination of the corners of a simplex of the subdivision, it is the weight
of the barycentre of `s`, and zero if this is not one of the corners.

See more: izmestiev-joswig-branched-coverings-triangulations p.31
Convention: the value is zero at a point that does not lie in the polyhedron of `K`. -/
noncomputable def coordinate (K : PreAbstractSimplicialComplex V) (x : V →₀ ℝ) (s : Finset V) : ℝ :=
  if h : ∃ c, IsCoordinates K x c then h.choose s else 0

end Published2.BarycentricSubdivision
