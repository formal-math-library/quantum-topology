import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The real Grassmannian of a Euclidean space

For a finite-dimensional real inner product space `E` and a natural number `d`, the
*Grassmannian* `Gr_d(E)` is the space of all `d`-dimensional linear subspaces (`d`-planes)
of `E`.  With `E = EuclideanSpace ℝ (Fin n)` it is the classical compact manifold
`Gr_{d,n} = O(n) / (O(d) × O(n - d))`.

A plane is the same thing as the orthogonal projection of `E` onto it, and this file uses the
projections as the points: `RealGrassmannian d E` is the set of self-adjoint idempotent operators
of rank `d` on `E`, a subset of the normed space of operators.  In this form the topology of the
Grassmannian (two planes are close when their orthogonal projections are close in operator norm)
is simply the subspace topology, so that Mathlib's instances for subtypes apply: the space is
metrisable and Hausdorff without further work.

## Main definitions

* `RealGrassmannian d E`: the space of `d`-planes of `E`, as orthogonal projections of rank `d`.
* `RealGrassmannian.toSubmodule`: the plane of a point, namely the range of the projection.
-/

universe u

/-- The **real Grassmannian** `Gr_d(E)` of `d`-dimensional linear subspaces of a
finite-dimensional real inner product space `E`.  A point is the orthogonal projection onto the
subspace: a continuous linear map `P : E → E` that is idempotent and self-adjoint and whose
range has dimension `d`.  The space has the subspace topology of the normed space of operators
on `E`.  For `E = EuclideanSpace ℝ (Fin n)` this is the Grassmannian `Gr_{d,n}`, the homogeneous
space `O(n) / (O(d) × O(n - d))`; it is empty when `d` exceeds the dimension of `E`.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: the index d is the dimension of the planes (not the codimension), and a plane is represented by the orthogonal projection onto it. -/
abbrev RealGrassmannian (d : ℕ) (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Type u :=
  {P : E →L[ℝ] E // IsStarProjection P ∧ Module.finrank ℝ P.range = d}

namespace RealGrassmannian

variable {d : ℕ} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The plane that a point of the Grassmannian stands for: the range of the projection. -/
def toSubmodule (P : RealGrassmannian d E) : Submodule ℝ E :=
  P.1.range

end RealGrassmannian
