/-
The quantum Yang–Baxter equation.
-/
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The quantum Yang–Baxter equation

An endomorphism `R` of `V ⊗ V` acts on each of the three pairs of factors of `V ⊗ V ⊗ V`; the
quantum Yang–Baxter equation relates the products of the three in the two orders. Composed with
the flip, a solution is a solution of the braid equation.
-/

open TensorProduct

variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for an endomorphism `R` of
`V ⊗ V`, in the endomorphisms of `(V ⊗ V) ⊗ V`. Here `R₁₂` is `R ⊗ id`, `R₂₃` is `id ⊗ R` and
`R₁₃` is `R₁₂` with the second and third factors exchanged.

See more: andruskiewitsch-schneider-pointed-hopf p.6
Convention: the leftmost factor is applied last; no invertibility is asked. -/
def IsQuantumYangBaxter (R : Module.End k (V ⊗[k] V)) : Prop :=
  let R₁₂ : Module.End k (V ⊗[k] V ⊗[k] V) := R.rTensor V
  let R₂₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.assoc k V V V).symm.conj (R.lTensor V)
  let R₁₃ : Module.End k (V ⊗[k] V ⊗[k] V) := (TensorProduct.rightComm k V V V).conj R₁₂
  R₁₂ * R₁₃ * R₂₃ = R₂₃ * R₁₃ * R₁₂
