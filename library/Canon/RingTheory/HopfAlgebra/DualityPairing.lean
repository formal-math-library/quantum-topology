/-
Hopf pairings between two Hopf algebras.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Hopf pairings

A bilinear form on a pair of Hopf algebras is a Hopf pairing when it exchanges products with
coproducts and units with counits, and is compatible with the antipodes.
-/

open TensorProduct Coalgebra

namespace HopfAlgebra

variable {k U H : Type*} [CommSemiring k] [Semiring U] [HopfAlgebra k U] [Semiring H]
  [HopfAlgebra k H]

/-- A Hopf pairing of two Hopf algebras `U` and `H`: a bilinear form with
`P (x y) a = ∑ P x a₁ * P y a₂`, `P x (a b) = ∑ P x₁ a * P x₂ b`, `P 1 a = ε a`, `P x 1 = ε x`
and `P (S x) a = P x (S a)`.

Original citation: Klimyk, Schmüdgen, Quantum Groups and Their Representations.
See more: standard notion (Koornwinder, General Compact Quantum Groups, a Tutorial, arXiv:hep-th/9401114,
Definition 1.13, (1.25)-(1.29): dual pairings of Hopf algebras; Hu and Hu, Double-bosonization and
Majid's conjecture, (IV), arXiv:1505.02620)
Convention: the pairing is not asked to be nondegenerate, and the order of the factors is kept on both sides. -/
structure IsHopfPairing (P : U →ₗ[k] H →ₗ[k] k) : Prop where
  /-- A product in the first algebra. -/
  mul_left : ∀ x y a,
    P (x * y) a = LinearMap.mul' k k (TensorProduct.map (P x) (P y) (comul a))
  /-- A product in the second algebra. -/
  mul_right : ∀ x a b,
    P x (a * b) = LinearMap.mul' k k (TensorProduct.map (P.flip a) (P.flip b) (comul x))
  /-- The unit of the first algebra. -/
  one_left : ∀ a, P 1 a = counit a
  /-- The unit of the second algebra. -/
  one_right : ∀ x, P x 1 = counit x
  /-- The antipodes are adjoint. -/
  antipode_left : ∀ x a, P (antipode k x) a = P x (antipode k a)

end HopfAlgebra
