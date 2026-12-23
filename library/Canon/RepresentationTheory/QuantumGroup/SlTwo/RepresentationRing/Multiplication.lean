import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplicities
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.TensorProduct
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The multiplication of the representation ring of `U_h(sl₂)`

The representation ring `R_A` of `U_h(sl₂)` over a commutative ring `A` is the free `A`-module on
the symbols `V_n`, `n ≥ 0`, with the `A`-bilinear multiplication induced by the tensor product of
representations.  This file says which multiplication that is.

## Main definitions

* `ComparisonTheorems.RepresentationRing.IsRepresentationRingMul`: the multiplication of `R_A`.
-/

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The representation ring `R_A` of `U_h(sl₂)` over a commutative ring `A` is the free module
`ℕ →₀ A` on the symbols `V_n`, `n ≥ 0`, where `V_n` is `Finsupp.single n 1`, with the `A`-bilinear
multiplication induced by the tensor product of representations.  This says that `μ` is that
multiplication: `V_m V_n = ∑_k c_k V_k` whenever `V_m ⊗ V_n ≅ ⨁_k V_k^{c_k}` as modules over
`U_h(sl₂)`, for a family `c` of multiplicities of which finitely many are not zero.

See more: habiro-unified-wrt p.20 -/
def IsRepresentationRingMul {A : Type*} [CommRing A]
    (μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A)) : Prop :=
  ∀ (m n : ℕ) (c : ℕ →₀ ℕ), IsIsomorphic (tensor (irrep m) (irrep n)) (directSum irrep c) →
    μ (.single m 1) (.single n 1) = c.sum fun k a => a • .single k 1

end ComparisonTheorems.RepresentationRing

end
