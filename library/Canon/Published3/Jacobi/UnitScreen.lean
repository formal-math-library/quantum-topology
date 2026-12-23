/-
Screens: the relative positions of points that run together.
-/
import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Screens

When the points of a set `A` run together, what is left of their relative position is a tuple of
vectors, not all equal, up to common translations and positive dilations.  Such a class is a
screen.  In a Euclidean space a screen has exactly one representative whose vectors have sum zero
and whose squares of norms have sum one.

## Main definitions

* `Published3.IsUnitScreen A u`: the tuple `u` is such a representative, extended by zero.
* `Published3.unitScreen A p`: the representative of the screen of the points `p` of `A`.
-/

noncomputable section

namespace Published3

variable {ι E : Type*} [NormedAddCommGroup E]

/-- A tuple `u` of vectors is the **normalised representative of a screen** for the set `A` of
points: the vectors of the points of `A` have sum zero and the squares of their norms have sum
one, and all other points get the vector zero.

See more: axelrod-singer-chern-simons-perturbation p.21
Convention: the condition that the sum vanishes says that `u` is orthogonal to the constant tuples, the tangent vectors of the small diagonal; vectors of different points of `A` may be equal. -/
def IsUnitScreen (A : Finset ι) (u : ι → E) : Prop :=
  (∀ i ∉ A, u i = 0) ∧ ∑ i ∈ A, u i = 0 ∧ ∑ i ∈ A, ‖u i‖ ^ 2 = 1

/-- The **screen of the points** `p i`, `i ∈ A`, by its normalised representative: the class of
the tuple of these points under translations and positive dilations.  From every point of `A` the
barycentre of `A` is subtracted, the differences are divided by the root of the sum of the
squares of their norms, and the value is zero outside `A`.

See more: axelrod-singer-chern-simons-perturbation p.21; thurston-integral-expressions-vassiliev p.7
Convention: meant for points of `A` that are not all equal; if they are, all values are zero. -/
def unitScreen [InnerProductSpace ℝ E] (A : Finset ι) (p : ι → E) : ι → E :=
  (A : Set ι).indicator fun i =>
    (Real.sqrt (∑ j ∈ A, ‖p j - A.centroid ℝ p‖ ^ 2))⁻¹ • (p i - A.centroid ℝ p)

end Published3

end
