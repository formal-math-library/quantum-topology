/-
The Kauffman bracket skein module of an oriented 3-manifold at a non-zero complex number.
-/
import Canon.Skein.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The skein module at a non-zero complex number

Let `M` be an oriented 3-manifold and let `S(M)` be its Kauffman bracket skein module over the
ring `ℂ[t, t⁻¹]` of Laurent polynomials, the variable `t` being the parameter `A` of the skein
relations.  For a non-zero complex number `ξ` the skein module of `M` at `ξ` is the quotient
`S_ξ(M) = S(M) / (t - ξ) S(M)`, a complex vector space on which `t` acts as the multiplication
by `ξ`.

## Main definitions

* `Skein.laurentVariable`: the variable `t` as a unit of `ℂ[t, t⁻¹]`.
* `Skein.specializationSubmodule o ξ`: the submodule `(t - ξ) S(M)` of `S(M)`.
* `Skein.SkeinModuleAt o ξ`: the skein module of `M` at `ξ`, a complex vector space and a
  module over `ℂ[t, t⁻¹]`.
* `Skein.SkeinModuleAt.mkQ o ξ`: the quotient map from `S(M)`.
-/

open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace Skein

/-- The variable `t` of the ring `ℂ[t, t⁻¹]` of Laurent polynomials with complex coefficients, as
a unit of this ring: its inverse is `t⁻¹`. -/
def laurentVariable : ℂ[T;T⁻¹]ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The submodule `(t - ξ) S(M)` of the Kauffman bracket skein module `S(M)` of the oriented
manifold `M` over `ℂ[t, t⁻¹]` at `A = t`: the set of all products `(t - ξ) x` with `x` in
`S(M)`. -/
def specializationSubmodule (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    Submodule ℂ[T;T⁻¹] (SkeinModule o ℂ[T;T⁻¹] laurentVariable) :=
  LinearMap.range (LinearMap.lsmul ℂ[T;T⁻¹] (SkeinModule o ℂ[T;T⁻¹] laurentVariable)
    (LaurentPolynomial.T 1 - LaurentPolynomial.C (ξ : ℂ)))

/-- The skein module `S_ξ(M)` of the oriented manifold `M` at the non-zero complex number `ξ`.
Let `S(M)` be the Kauffman bracket skein module of `M` over the ring `ℂ[t, t⁻¹]` of Laurent
polynomials with complex coefficients, in which the variable `t` is the parameter `A` of the
skein relations.  Then `S_ξ(M)` is the quotient `S(M) / (t - ξ)` of `S(M)` by its submodule
`(t - ξ) S(M)`, regarded as a vector space over `ℂ`: the scalars are restricted from
`ℂ[t, t⁻¹]` to the constants.  In the quotient `t` acts as the multiplication by `ξ`.  The
number `ξ` may be a root of unity, but need not be.

See more: standard textbooks
Convention: the manifold is any oriented smooth manifold in Mathlib's sense, with or without boundary, and the links are framed links in its interior, as for `Skein.SkeinModule`, where skein relations exist only in dimension three; the non-zero number `ξ` is given as a unit of `ℂ`. -/
def SkeinModuleAt (o : Manifold.Orientation I M) (ξ : ℂˣ) : Type _ :=
  RestrictScalars ℂ ℂ[T;T⁻¹]
    (SkeinModule o ℂ[T;T⁻¹] laurentVariable ⧸ specializationSubmodule o ξ)
deriving AddCommGroup, Module ℂ, Module ℂ[T;T⁻¹]

instance (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    IsScalarTower ℂ ℂ[T;T⁻¹] (SkeinModuleAt o ξ) :=
  RestrictScalars.isScalarTower ℂ ℂ[T;T⁻¹]
    (SkeinModule o ℂ[T;T⁻¹] laurentVariable ⧸ specializationSubmodule o ξ)

/-- The quotient map from the Kauffman bracket skein module over `ℂ[t, t⁻¹]` onto the skein
module at `ξ`. -/
def SkeinModuleAt.mkQ (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    SkeinModule o ℂ[T;T⁻¹] laurentVariable →ₗ[ℂ[T;T⁻¹]] SkeinModuleAt o ξ :=
  (specializationSubmodule o ξ).mkQ

end Skein
