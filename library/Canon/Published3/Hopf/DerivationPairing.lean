/-
The pairing of functions with the enveloping algebra of a Lie algebra of vector fields.
-/
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.Derivation.Lie

/-!
# The pairing of functions with differential operators

A Lie algebra of vector fields differentiates functions, and its enveloping algebra acts on them by
differential operators of all orders.  An operator and a function have a number as pairing, the
value at a base point of what the operator makes of the function.

## Main definition

* `Published3.derivationPairing ρ ε`: this pairing.
-/

noncomputable section

namespace Published3

variable {k 𝔤 O : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] [CommRing O] [Algebra k O]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let `O` be the algebra of functions on a space with a base point, and `ε f` the value of the
function `f` at this point.  Let a Lie algebra `𝔤` act on `O` by derivations, through `ρ`.  The
**pairing** of the enveloping algebra of `𝔤` with `O` takes `u` and `f` to the value `ε (u f)`.
Here a product `X₁ ⋯ Xₘ` of elements of `𝔤` acts on `f` as `ρ X₁ (⋯ (ρ Xₘ f))`.

See more: jordan-quantum-d-modules p.8
Convention: any commutative algebra `O` over a commutative ring, any `𝔤` and any point `ε` in place of the functions on an algebraic group, its left-invariant vector fields and its unit. -/
def derivationPairing (ρ : 𝔤 →ₗ⁅k⁆ Derivation k O O) (ε : O →ₐ[k] k) :
    UniversalEnvelopingAlgebra k 𝔤 →ₗ[k] O →ₗ[k] k :=
  LinearMap.compRight k ε.toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.lift k
      ((LieModule.toEnd k (Derivation k O O) O).comp ρ)).toLinearMap

end Published3
