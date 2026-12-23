/-
Hopf *-algebras whose star reverses the coproduct.
-/
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Hopf *-algebras

Let `A` be a Hopf algebra over a ring `k` with a conjugation, such as the complex numbers, and let
`x ↦ x*` be a conjugate-linear involution of `A` that reverses products. There are two ways to let
it act on `A ⊗ A`: one can keep the order of the factors or exchange them. Here they are exchanged,
`(x ⊗ y)* = y* ⊗ x*`, as for the quantum groups at a parameter of absolute value one, and `A` is a
Hopf *-algebra when its structure maps commute with the star.

## Main definitions

* `Published3.IsHopfStarAlgebra k A`: the star ring `A` is a Hopf *-algebra.
-/

namespace Published3

open TensorProduct

/-- The Hopf algebra `A` over `k`, with a star operation `x ↦ x*`, is a **Hopf *-algebra**: the
counit, the coproduct and the antipode commute with the star, `ε(x*)` being the conjugate of `ε(x)`,
`Δ(x*) = Δ(x)*` and `S(x*) = S(x)*`. On `A ⊗ A` the star is `(x ⊗ y)* = y* ⊗ x*`, so that the star
of `A` reverses the coproduct: if `Δ(x) = ∑ x₁ ⊗ x₂` then `Δ(x*) = ∑ x₂* ⊗ x₁*`.

See more: alekseev-grosse-schomerus-i p.15
See more: alekseev-grosse-schomerus-i p.16
See more: alekseev-grosse-schomerus-i p.15
See more: alekseev-grosse-schomerus-i p.16
Convention: `k` is any commutative ring with a conjugation; the source takes the complex numbers. -/
structure IsHopfStarAlgebra (k A : Type*) [CommRing k] [StarRing k] [Ring A] [HopfAlgebra k A]
    [StarRing A] [StarModule k A] : Prop where
  /-- The counit of `x*` is the conjugate of the counit of `x`. -/
  counit_star (x : A) :
    Coalgebra.counit (R := k) (star x) = star (Coalgebra.counit (R := k) x)
  /-- `Δ(x*) = Δ(x)*`, where `(x ⊗ y)* = y* ⊗ x*`: Mathlib's star of `A ⊗ A` keeps the factors in
  their order, so it is followed by their exchange. -/
  comul_star (x : A) : Coalgebra.comul (R := k) (star x) =
    TensorProduct.comm k A A (star (Coalgebra.comul (R := k) x))
  /-- `S(x*) = S(x)*`. -/
  antipode_star (x : A) :
    HopfAlgebra.antipode k (star x) = star (HopfAlgebra.antipode k x)

end Published3
