import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Haar measure in exponential coordinates

Let `G` be a Lie group with Lie algebra `L`. Near `0` the exponential map is a chart of `G`, in
which a left Haar measure has a density with respect to Lebesgue measure. The differential of the
exponential map at `X`, read by left translation, is `(1 - exp (-ad X)) / ad X`, and so the density
is the absolute value of the determinant of this endomorphism of `L`.

## Main definition

* `Published3.haarExpDensity b x`: the density at the point with coordinates `x` in the basis `b`.
-/

namespace Published3

open Matrix

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℝ L]

/-- The density of a left Haar measure of a Lie group with Lie algebra `L` in exponential
coordinates, that is the Jacobian of the exponential map. At the point `X = ∑ x i • b i`, where `b`
is a basis of `L`, it is the absolute value of the determinant of
`(1 - exp (-ad X)) / ad X = ∑ (-1) ^ n / (n + 1)! • ad X ^ n`.

Original citation: Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces.
See more: standard notion (Falorsi, de Haan, Davidson and Forré, Reparameterizing distributions on Lie groups,
arXiv:1903.02958, Theorem 3.1 and Theorem D.2)
Convention: the Haar measure is the one with density `1` at `X = 0`, for the coordinates `x`. -/
noncomputable def haarExpDensity (b : Module.Basis ι ℝ L) (x : ι → ℝ) : ℝ :=
  |(∑' n : ℕ, ((-1) ^ n / (n + 1).factorial : ℝ) •
    LinearMap.toMatrix b b (LieAlgebra.ad ℝ L (∑ i, x i • b i)) ^ n).det|

end Published3
