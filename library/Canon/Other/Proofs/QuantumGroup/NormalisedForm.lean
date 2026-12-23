import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Logic.Relation

/-!
# Invariant forms normalised on long roots

For a reductive group with character lattice `X` a non-degenerate invariant symmetric form on the
Lie algebra is the same as a non-degenerate symmetric form on `X ⊗ ℂ` that is invariant under the
Weyl group. It is normalised when on every simple component the long roots have squared length
two; the symmetrisers of the Cartan datum then are half squared lengths up to a common factor.
-/

open scoped TensorProduct

namespace Canon.RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]

/-- `B` is a non-degenerate invariant symmetric form, written on the character lattice, that
gives the long roots of every simple component squared length two, and `L` is the symmetriser
`d` of the long roots: `d i ≤ L`, with equality somewhere on every component, and
`B(α_i, μ) = (d i / L) ⟨h_i, μ⟩`, so that `B(α_i, α_i) = 2 d i / L`. So the symmetrisers have to
take one value on the long roots of all components; otherwise no pair `(L, B)` is normalised.


-/
def IsNormalisedForm (R : RootDatum D X) (L : ℕ) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℂ) : Prop :=
  (∀ μ ν, B μ ν = B ν μ) ∧
    Function.Injective (B.liftBaseChange ℂ) ∧
    (∀ i, D.d i ≤ L) ∧
    (∀ i, ∃ j, Relation.ReflTransGen (fun a b => D.a a b ≠ 0) i j ∧ D.d j = L) ∧
    ∀ i μ, (L : ℂ) * B (R.root i) μ = D.d i * R.coroot i μ

end Canon.RootDatum
