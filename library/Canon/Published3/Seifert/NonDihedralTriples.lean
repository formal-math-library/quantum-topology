/-
The orders of three cone points of a spherical or Euclidean orbifold.
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Multiset.ZeroCons

/-!
# Spherical and Euclidean orbifolds with three cone points

The sphere with three cone points is a hyperbolic orbifold with few exceptions.  These are the
family `(2, 2, n)` of the dihedral groups and six triples of orders.

## Main definition

* `Published3.Seifert.nonDihedralTriples`: the six triples.
-/

namespace Published3.Seifert

/-- The orders of the cone points of the elliptic and parabolic orbifolds with three cone points on
the sphere, apart from the elliptic family `(2, 2, n)`.

See more: thurston-gt3m-notes p.330
Convention: of the source's table this is the part for the sphere with three cone points, without `(2, 2, n)`. -/
def nonDihedralTriples : Finset (Multiset ℕ) :=
  {{2, 3, 3}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 4}, {3, 3, 3}}

end Published3.Seifert
