import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# First-order operators of Dirac type on open sets of `ℝⁿ`

A first-order operator `D u = ∑ i, γ i ∂_i u + B u` between functions with values in real inner
product spaces `V` and `W` has the principal symbol `σ(x, ξ) = ∑ i, ξ i • γ i x`. The operator is of
Dirac type when the symbol of every non-zero covector is a positive multiple of an isometry. The
square of the factor is then a positive definite quadratic form in the covector, the metric for
which `D` is a Dirac operator. Operators between complex bundles are included, with the real part of
the hermitian product.

Along the level sets of a function `t` such an operator has the form `σ(dt) (∂_N + S)`, with `N` the
normal direction and `S` an operator that differentiates only along the level sets. This form is the
starting point of the proofs of unique continuation.

## Main definitions

* `Published3.DiracType.principalSymbol γ x ξ`: the principal symbol.
* `Published3.DiracType.IsDiracType γ U`: operators of Dirac type with continuously differentiable
  coefficients.
* `Published3.DiracType.covectorMetric γ x`: the matrix of the metric on covectors.
* `Published3.DiracType.covectorNormSq γ x ξ`: the square of the length of a covector.
* `Published3.DiracType.IsLevelSplitting γ t U N S`: the form `σ(dt) (∂_N + S)` of the operator
  along the level sets of the function `t`.
-/

noncomputable section

namespace Published3.DiracType

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The **principal symbol** at the covector `ξ` of the first-order operator on `ℝⁿ` with the
coefficients `γ i`, that is, of `D u (x) = ∑ i, γ i x (∂_i u x) + B x (u x)`: the linear map
`∑ i, ξ i • γ i x`.

See more: bohn-intro-sw-3-manifolds p.121
Convention: for operators of order one between functions on ℝⁿ with values in real inner product spaces; the symbol carries no imaginary unit. -/
def principalSymbol (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) : V →L[ℝ] W :=
  ∑ i, ξ i • γ i x

/-- The first-order operators with the coefficients `γ i` are **of Dirac type** on the set `U`: the
coefficients are continuously differentiable on `U`, and at every point of `U` the principal symbol
of every non-zero covector is a positive multiple of an isometry of `V` onto `W`.

Original citation: Booß-Bavnbek, Wojciechowski, Elliptic Boundary Problems for Dirac Operators.
See more: standard notion (Bär and Ballmann, Guide to boundary value problems for Dirac-type operators,
arXiv:1307.3021, §2.1, eq. (6)-(7); §2.2; Nicolaescu, Lectures on the Geometry of Manifolds) -/
def IsDiracType (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (γ i) U) ∧ ∀ x ∈ U, ∀ ξ : Fin n → ℝ, ξ ≠ 0 →
    ∃ c : ℝ, 0 < c ∧ ∃ e : V ≃ₗᵢ[ℝ] W, ∀ v, principalSymbol γ x ξ v = c • e v

section Metric

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The **metric on covectors** of the first-order operators with the coefficients `γ i`, at the
point `x`: the matrix with the entries `tr (γ i x* ∘ γ j x) / dim V`. For an operator of Dirac type
it is the matrix `g` with `|σ(x, ξ) v|² = g(ξ, ξ) |v|²` for all covectors `ξ` and all vectors `v`,
the inverse of the matrix of the Riemannian metric for which it is a Dirac operator.

Original citation: Booß-Bavnbek, Wojciechowski, Elliptic Boundary Problems for Dirac Operators.
See more: standard notion (Bär and Ballmann, Guide to boundary value problems for Dirac-type operators,
arXiv:1307.3021, §2.1, eq. (6)-(7); §2.2; Nicolaescu, Lectures on the Geometry of Manifolds) -/
def covectorMetric (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Module.finrank ℝ V : ℝ)⁻¹ *
    LinearMap.trace ℝ V (LinearMap.adjoint (γ i x : V →ₗ[ℝ] W) ∘ₗ (γ j x : V →ₗ[ℝ] W))

/-- The square of the length of the covector `ξ` at the point `x`, in the metric of the first-order
operators with the coefficients `γ i`.

Original citation: Booß-Bavnbek, Wojciechowski, Elliptic Boundary Problems for Dirac Operators.
See more: standard notion (Bär and Ballmann, Guide to boundary value problems for Dirac-type operators,
arXiv:1307.3021, §2.1, eq. (6)-(7); §2.2; Nicolaescu, Lectures on the Geometry of Manifolds) -/
def covectorNormSq (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ξ i * ξ j * covectorMetric γ x i j

end Metric

/-- The differential of the function `t` at `x`, as a covector: the partial derivatives. -/
def differential (t : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i => fderiv ℝ t x (EuclideanSpace.single i 1)

/-- The operator `∑ i, γ i ∂_i` has on the set `U` the form `σ(dt) (∂_N + S)` along the level sets
of the function `t`, with `∂_N = ∑ i, N i ∂_i` and `S = ∑ i, S i ∂_i`. Here `N` is a vector field
with `dt(N) = 1`, and `S` is an operator on `V`-valued functions that differentiates only in the
directions of the level sets and whose coefficients are skew-adjoint, so that `S` is formally
self-adjoint up to terms of order zero.

Original citation: Booß-Bavnbek, Wojciechowski, Elliptic Boundary Problems for Dirac Operators.
See more: standard notion (Bär and Ballmann, Guide to boundary value problems for Dirac-type operators,
arXiv:1307.3021, §2.1, eq. (6)-(7); §2.2; Nicolaescu, Lectures on the Geometry of Manifolds) -/
structure IsLevelSplitting (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] W)
    (t : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (N : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (S : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V) : Prop where
  /-- The function `t` grows with speed one along `N`. -/
  normal : ∀ x ∈ U, ∑ i, differential t x i * N x i = 1
  /-- The operator `S` does not differentiate across the level sets. -/
  tangential : ∀ x ∈ U, principalSymbol S x (differential t x) = 0
  /-- The coefficients of `S` are skew-adjoint. -/
  skew : ∀ x ∈ U, ∀ i v w, inner ℝ (S i x v) w = -inner ℝ v (S i x w)
  /-- The coefficients of `σ(dt) (∂_N + S)` are the given ones. -/
  split : ∀ x ∈ U, ∀ i v,
    γ i x v = principalSymbol γ x (differential t x) (N x i • v + S i x v)

end Published3.DiracType
