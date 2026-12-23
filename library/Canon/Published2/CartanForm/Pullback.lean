/-
The invariant three-form of a matrix group, pulled back to a vector space.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The invariant three-form of a matrix group in coordinates

An invariant bilinear form `P` on the Lie algebra of a Lie group gives the invariant three-form
`-(1/6) P(ω ∧ [ω, ω])`, with `ω` the Maurer–Cartan form. For `SL(n, ℂ)` and `P = (1/2) Tr` its
pull-back is the form whose integral is `i` times the complex volume. Here the group consists of
invertible elements of an algebra, such as matrices, and the form is pulled back along a map `f`
defined on a vector space, where `f^* ω = f⁻¹ df`.

## Main definitions

* `Published2.CartanForm.pullback P f x`: the pulled-back form at the point `x`.
-/

noncomputable section

namespace Published2.CartanForm

variable {E A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing A] [NormedAlgebra ℝ A]
  [AddCommGroup F] [Module ℝ F]

/-- The **invariant three-form** `σ(P) = -(1/6) P(ω ∧ [ω, ω])` of a matrix group, pulled back along
a map `f` to the group: at the point `x` its value on the vectors `u, v, w` is
`-P(θ u, [θ v, θ w])`, where `θ = f⁻¹ df` is the pull-back of the Maurer–Cartan form `ω`. For a map
of three parameters to `SL(n, ℂ)` and `P = (1/2) Tr` the value `-(1/2) Tr (θ u [θ v, θ w])` on the
coordinate vectors is the density whose integral is `i` times the complex volume.

See more: gtz-complex-volume-sl p.10
See more: gtz-complex-volume-sl p.11
Convention: products of forms are without factorials, so that `[ω, ω] (v, w) = 2 [ω v, ω w]`; `P` may be any bilinear form on any normed algebra, the source's being symmetric and invariant. -/
def pullback (P : A →ₗ[ℝ] A →ₗ[ℝ] F) (f : E → A) (x u v w : E) : F :=
  let θ : E → A := fun y => Ring.inverse (f x) * fderiv ℝ f x y;
  -P (θ u) (θ v * θ w - θ w * θ v)

end Published2.CartanForm

end
