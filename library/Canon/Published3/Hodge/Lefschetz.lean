/-
The Lefschetz operator of a two-form, its dual, and the degree operator of an exterior algebra.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-!
# Lefschetz operators on an exterior algebra

Let `M` be a module over a commutative ring `R`, for instance the one-forms at a point of a manifold
over the real numbers, or all one-forms over the smooth functions.  The forms are the elements of
the exterior algebra of `M`, and the polyvectors those of the exterior algebra of the dual of `M`.
A two-form `ω` gives the Lefschetz operator `L`, and the bivector inverse to `ω` gives the dual
Lefschetz operator `Λ`.  With the degree operator, shifted to be symmetric about the middle degree,
they form an `sl₂` triple.

## Main definitions

* `Published3.Hodge.lefschetzOperator ω`: the product with `ω`.
* `Published3.Hodge.contraction`: the contraction of forms with polyvectors, which for a bivector is
  a dual Lefschetz operator.
* `Published3.Hodge.degreeOperator`: the operator that is `k` on the forms of degree `k`.
-/

noncomputable section

namespace Published3.Hodge

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The **Lefschetz operator** `L` of a two-form `ω`: the exterior product `α ↦ ω ∧ α`.

Original citation: Huybrechts, Complex geometry.
See more: standard notion (Schnell, Complex Manifolds)
Convention: `ω` may be any form; the usual choice is the fundamental form of a Hermitian vector space. -/
def lefschetzOperator (ω : ExteriorAlgebra R M) : Module.End R (ExteriorAlgebra R M) :=
  LinearMap.mulLeft R ω

variable (R M)

/-- The **contraction** of forms with polyvectors.  A vector `u`, a linear function on one-forms,
acts as the antiderivation `ι u` of the forms with `ι u (m) = u m` for one-forms `m`, and a product
`u₁ ∧ ⋯ ∧ uₖ` acts as `ι u₁ ∘ ⋯ ∘ ι uₖ`.  The contraction with a bivector `∑ P a b u a ∧ u b` is the
operator `∑ P a b ι (u a) ι (u b)`.  For the bivector `∑ yⱼ* ∧ xⱼ*`, the inverse of the two-form
`∑ xⱼ ∧ yⱼ`, it is the **dual Lefschetz operator** `Λ`.

Original citation: Huybrechts, Complex geometry.
See more: standard notion (Schnell, Complex Manifolds) -/
def contraction :
    ExteriorAlgebra R (Module.Dual R M) →ₐ[R] Module.End R (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨CliffordAlgebra.contractLeft, fun u =>
    LinearMap.ext (CliffordAlgebra.contractLeft_contractLeft u)⟩

/-- The **degree operator** of the exterior algebra of `M`, which multiplies the forms of degree `k`
by `k`.

Original citation: Huybrechts, Complex geometry.
See more: standard notion (Schnell, Complex Manifolds)
Convention: the usual counting operator `H` is this operator minus half the rank of `M`. -/
def degreeOperator : Module.End R (ExteriorAlgebra R M) :=
  (DirectSum.decomposeLinearEquiv fun k : ℕ => ⋀[R]^k M).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun k : ℕ => (k : R) • LinearMap.id) ∘ₗ
      (DirectSum.decomposeLinearEquiv fun k : ℕ => ⋀[R]^k M).toLinearMap

end Published3.Hodge

end
