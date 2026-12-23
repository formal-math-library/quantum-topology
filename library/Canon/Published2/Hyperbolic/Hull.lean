/-
The convex hull of points of hyperbolic 3-space and of its sphere at infinity.
-/
import Canon.Hyperbolic.IdealSimplex
import Canon.Published2.HermitianModel
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Hyperbolic convex hulls

The Hermitian matrices of size two form a real vector space with the quadratic form `det`. The
points of hyperbolic 3-space are the positive definite matrices of determinant one, and the points
of the sphere at infinity are the rays of positive semidefinite matrices of determinant zero. Planes
and half-spaces of hyperbolic space are cut out by linear planes and half-spaces, so convexity is
that of the cones over subsets of hyperbolic space.

## Main definitions

* `Published2.Hyperbolic.hull S`: the hyperbolic convex hull of the set `S`.
-/

open Hyperbolic

namespace Published2.Hyperbolic

/-- The **hyperbolic convex hull** of a set `S` of points of hyperbolic 3-space and of its sphere at
infinity `ℂ ∪ {∞}`: the points of hyperbolic space whose Hermitian matrix is a combination, with
nonnegative real coefficients, of the Hermitian matrices of finitely many points of `S`. In the
projective model these are the points of hyperbolic space in the Euclidean convex hull of `S`.

See more: thurston-gt3m-notes p.137 ; thurston-gt3m-notes p.186
Convention: dimension three; a point at infinity has the matrix `(|v|², v; conj v, 1)`, or `(1, 0; 0, 0)` for `∞`, of which only the ray matters; the hull consists of points of hyperbolic space alone, without its points at infinity, and no closure is taken. -/
def hull (S : Set (UpperHalfSpace ⊕ OnePoint ℂ)) : Set UpperHalfSpace :=
  {p | HermitianModel.toHermitian p ∈
    PointedCone.hull ℝ (Sum.elim HermitianModel.toHermitian idealPointMatrix '' S)}

end Published2.Hyperbolic
