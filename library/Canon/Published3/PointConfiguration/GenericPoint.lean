/-
Points in general position with respect to a configuration.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Generic points

The hyperplanes that are spanned by points of a configuration cut the space into chambers.  A point
off all these hyperplanes is generic.  If it belongs to the convex hull of the configuration, then
it lies in the interior of a simplex in every triangulation of the configuration.

## Main definition

* `Published3.PointConfiguration.IsGenericPoint p x`: the point `x` is generic for `p`.
-/

namespace Published3.PointConfiguration

/-- The point `x` is *generic* for the configuration `p`: it lies in none of the affine subspaces
that are spanned by some of the points and do not contain all of them.

See more: standard textbooks
Convention: the configuration need not span the space; if it does, the subspaces are those contained in the hyperplanes spanned by points of the configuration. -/
def IsGenericPoint {J E : Type*} [AddCommGroup E] [Module ℝ E] (p : J → E) (x : E) : Prop :=
  ∀ C : Set J, affineSpan ℝ (p '' C) ≠ affineSpan ℝ (Set.range p) → x ∉ affineSpan ℝ (p '' C)

end Published3.PointConfiguration
