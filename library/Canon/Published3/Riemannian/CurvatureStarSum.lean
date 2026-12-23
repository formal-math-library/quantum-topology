/-
The quadratic terms in the evolution equations of the derivatives of the curvature.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Published3.Riemannian.StarNotation
import Mathlib.Algebra.Order.Antidiag.Prod

/-!
# Quadratic expressions in the derivatives of the curvature

Under the Ricci flow the `k`-th covariant derivative of the curvature tensor satisfies
`∂_t ∇ᵏRm = Δ∇ᵏRm + ∑_{i+j=k} ∇ⁱRm * ∇ʲRm`.

* `Published3.Riemannian.IsCurvatureStarSum g k C`: the tensor `C` is of the form
  `∑_{i+j=k} ∇ⁱRm * ∇ʲRm` in Hamilton's star notation.
-/

namespace Published3.Riemannian

/-- The tensor `C` is of the form `∑_{i+j=k} ∇ⁱRm * ∇ʲRm` in Hamilton's star notation: it is a sum
of tensors of the form `∇ⁱRm * ∇ʲRm`, one for each pair `i`, `j` with `i + j = k`, where `Rm` is the
Riemann curvature tensor of the metric. The metrics `g t` and the tensors `C t` may depend on a
parameter `t`, such as the time of a flow; the coefficients in the star notation do not.

Original citation: Hamilton, Three-manifolds with positive Ricci curvature.
See more: standard notion (Cao, Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, 1.3 (after Hamilton, 1982))
Convention: the curvature tensor has all indices lowered, and the metric is given in coordinates on ℝⁿ; a term that does not occur has the coefficient 0. -/
def IsCurvatureStarSum {T : Type*} {n : ℕ}
    (g : T → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (k : ℕ) {l : ℕ} (C : T → CovariantTensor n l) : Prop :=
  ∃ B : ℕ × ℕ → T → CovariantTensor n l,
    (∀ p ∈ Finset.antidiagonal k, IsStarProduct g
      (fun t => iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.1)
      (fun t => iteratedCovariantDerivative (g t) (riemannTensor (g t)) p.2) (B p)) ∧
    C = ∑ p ∈ Finset.antidiagonal k, B p

end Published3.Riemannian
