/-
Weights on chains of faces.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Chain

/-!
# Chains of faces

The barycentric subdivision of a polytope, or of a complex of polytopes, has a vertex for every face
and a simplex for every chain of faces.  A point of it is given by weights on the faces of a chain,
and it lies at the mean of the centres of these faces with these weights.

## Main definitions

* `Published3.polytopeCentre F`: the centre of a polytope, the mean of its vertices.
* `Published3.chainWeights Q`: the weights on chains of a partially ordered set.
* `Published3.chainPoint w`: the mean of the centres of some polytopes with the weights `w`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **centre of a polytope** `F`: the mean of its vertices.  The centres of the faces of a
polytope are the vertices of its barycentric subdivision.

See more: standard textbooks
Convention: the vertices are the extreme points, and each has the same weight; for a set that has no extreme point, or infinitely many, the value is `0`. -/
noncomputable def polytopeCentre (F : Set E) : E :=
  ((F.extremePoints ℝ).ncard : ℝ)⁻¹ • ∑ᶠ v ∈ F.extremePoints ℝ, v

/-- The **weights on chains** of the partially ordered set `Q`: nonnegative weights with the sum `1`
on the elements of a finite chain.  They are the points of the order complex of `Q`, in barycentric
coordinates.

See more: standard textbooks
Convention: the topology is that of pointwise convergence; on a finite set `Q` it is the usual topology of the complex. -/
def chainWeights (Q : Type*) [PartialOrder Q] : Set (Q → ℝ) :=
  {w | (∀ x, 0 ≤ w x) ∧ w.support.Finite ∧ IsChain (· ≤ ·) w.support ∧ ∑ᶠ x, w x = 1}

/-- The **point with the weights** `w` on some polytopes: the sum of their centres, each times its
weight.  For weights on chains of faces this is the map from the order complex of the faces to the
barycentric subdivision.

See more: standard textbooks
Convention: when infinitely many terms of the sum are not zero the value is `0`. -/
noncomputable def chainPoint {A : Set (Set E)} (w : A → ℝ) : E :=
  ∑ᶠ F, w F • polytopeCentre (F : Set E)

end Published3
