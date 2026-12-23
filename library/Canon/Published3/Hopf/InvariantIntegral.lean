/-
Invariant integrals on a Hopf algebra and their normalisation by an R-matrix.
-/
import Canon.Hopf.Integral

/-!
# Invariant integrals

Let `A` be a Hopf algebra over a commutative ring `k` with antipode `S`. A left integral on `A` is
a linear form `σ` with `(id ⊗ σ) (Δ x) = σ x • 1`, `Hopf.IsLeftIntegralOn`.

* `Published3.IsInvariantIntegral k σ`: the linear form `σ` is a left integral on `A` with
  `σ (x * y) = σ (y * S (S x))`.
* `Published3.IsNormalisedInvariantIntegral k R σ`: moreover `(σ ⊗ σ) (R₁₂ R₂₁) = 1` for the
  two-tensor `R`.

For a ribbon Hopf algebra `A` with universal R-matrix `R` whose category of finite-dimensional
modules is 3-modular such a form `σ` is the integral from which Lyubashenko's invariants of
3-manifolds are made.
-/

open TensorProduct

namespace Published3

variable (k : Type*) {A : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]

/-- An *invariant integral* on a Hopf algebra `A` with antipode `S`: a left integral `σ` on `A` with
`σ (x * y) = σ (y * S (S x))` for all `x` and `y`. When `A` is finite-dimensional and has a
universal R-matrix, these are the two-sided integrals of the braided Hopf algebra that is made of
`A`.

Convention: zero is an invariant integral, as it is a left integral; in the source `σ` is a combination of matrix elements of finite-dimensional modules, as every linear form is when `A` is finite-dimensional.

See more: lyubashenko-invariants-mcg p.17 -/
structure IsInvariantIntegral (σ : A →ₗ[k] k) : Prop where
  /-- `σ` is a left integral on `A`. -/
  integral : Hopf.IsLeftIntegralOn k σ
  /-- `σ` is cyclic up to the square of the antipode. -/
  apply_mul : ∀ x y : A, σ (x * y) = σ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x))

/-- An invariant integral `σ` on a Hopf algebra `A` is *normalised*, for the universal R-matrix
`R = R₁₂` of `A` with flip `R₂₁`, when `(σ ⊗ σ) (R₁₂ R₂₁) = 1`.

Convention: the formula is taken for any two-tensor `R`; in the source `R` is the universal R-matrix of a 3-modular ribbon Hopf algebra, and then `σ` is determined up to its sign.

See more: lyubashenko-invariants-mcg p.21 -/
structure IsNormalisedInvariantIntegral (R : A ⊗[k] A) (σ : A →ₗ[k] k) : Prop
    extends IsInvariantIntegral k σ where
  /-- `(σ ⊗ σ) (R₁₂ R₂₁) = 1`. -/
  map_monodromy : LinearMap.mul' k k (TensorProduct.map σ σ (R * TensorProduct.comm k A A R)) = 1

end Published3
