/-
The affine dependence between the points of an affine basis and one more point.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Basis

/-!
# The affine dependence of a basis and a point

A configuration of `d + 2` points that span a space of dimension `d` has one affine dependence up to
a factor. If the points without `x` form an affine basis, the coefficient of `x` is not zero and can
be made `1`. The signs of the coefficients then split the configuration into the two halves of a
circuit and the points that do not take part in it.

## Main definition

* `Published3.PointConfiguration.basisDependence b x`: the dependence of the affine basis `b` and
  the point `x` with coefficient `1` at `x`.
-/

namespace Published3.PointConfiguration

/-- The *affine dependence* between the points of an affine basis `b` and a further point `x`, with
coefficient `1` at `x`: the coefficient of the basis point `b i` is the opposite of the `i`-th
barycentric coordinate of `x`.  The label `none` is that of `x`, and `some i` is that of `b i`.

See more: ghrs-1-efficient-triangulations p.35
Convention: the source knows the dependence up to a factor and makes the positive coefficients add up to `1` where it needs a choice; here the coefficient of `x` is `1`. -/
noncomputable def basisDependence {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis ι ℝ E) (x : E) : Option ι → ℝ
  | none => 1
  | some i => -b.coord i x

end Published3.PointConfiguration
