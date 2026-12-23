/-
Covariant derivatives of contravariant two-tensor fields.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic

/-!
# Covariant derivatives of contravariant two-tensors

An affine connection on an open subset of `ℝⁿ` is given by its connection symbols
`Γ : ℝⁿ → ℝⁿ → ℝⁿ → ℝⁿ`, with `∇_u w = D_u w + Γ(u, w)`. The inverse `g^bc` of a metric is a tensor
field with two upper indices.

* `Published3.Riemannian.contravariantDerivative Γ H y u`: the covariant derivative `∇_u H` at the
  point `y` of a field `H` of tensors with two upper indices.
-/

namespace Published3.Riemannian

/-- The **covariant derivative** `∇_u H` at the point `y` of a contravariant two-tensor field
`H = ∑ H^bc ∂_b ⊗ ∂_c` in the direction `u`, for the affine connection with the symbols `Γ`, so that
`∇_u w = D_u w + Γ(u, w)` for vector fields. In components it is
`∇_a H^bc = ∂_a H^bc + ∑ Γ^b_ad H^dc + ∑ Γ^c_ad H^bd`.

See more: standard notion (covariant derivative of a tensor field for an affine connection)
Convention: the direction is the first argument of the symbols after the point; derivatives are fderiv, 0 where a component is not differentiable. -/
noncomputable def contravariantDerivative {n : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (y u : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun b c => fderiv ℝ (fun z => H z b c) y u +
    ∑ d, Γ y u (EuclideanSpace.single d 1) b * H y d c +
    ∑ d, Γ y u (EuclideanSpace.single d 1) c * H y b d

end Published3.Riemannian
