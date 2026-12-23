import Canon.Published2.Pseudomanifold.Basic
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# Closed oriented pseudomanifolds

In a pseudomanifold every ridge lies in exactly two facets. An orientation orders the vertices of
each facet, up to even permutations, so that the two facets at a ridge induce opposite orientations
on it.

## Main definitions

* `Published2.Pseudomanifold.ClosedOriented V n`: the closed oriented pseudomanifolds of dimension
  `n` with vertices in `V`.
-/

namespace Published2.Pseudomanifold

/-- A **closed oriented pseudomanifold** of dimension `n` with vertices in `V`: a finite complex,
pure of dimension `n`, in which each ridge lies in exactly two facets, with an orientation. The
orientation gives a sign to each list of the vertices of a facet, which changes under odd
permutations, and two facets at one ridge induce opposite orientations on it.

See more: standard textbooks
See more: izmestiev-joswig-branched-coverings-triangulations p.9
Convention: closed means finite; the complex need not be strongly connected, and it may have no face; in dimension zero it consists of two points, whose signs are free; the orientation is one of the realisation whose vertices are the basis vectors of `V →₀ ℝ`. -/
structure ClosedOriented (V : Type*) [DecidableEq V] (n : ℕ) where
  /-- The complex. -/
  complex : PreAbstractSimplicialComplex V
  /-- It has finitely many faces. -/
  finite : complex.faces.Finite
  /-- It is a pseudomanifold of dimension `n`. -/
  isPseudomanifold : IsPseudomanifold complex n
  /-- An orientation of its facets. -/
  orientation : complex.realization.Orientation n

end Published2.Pseudomanifold
