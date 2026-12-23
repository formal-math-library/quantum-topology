import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Antipodes of a bialgebra

The predicate that a linear endomorphism of a bialgebra is an antipode.
-/

open Coalgebra

universe u v

namespace LinearMap

variable (R : Type u) {A : Type v} [CommSemiring R] [Semiring A] [Bialgebra R A]

/-- A linear map `S : A → A` on a bialgebra `A` over `R` is an antipode when
`m ∘ (S ⊗ id) ∘ Δ = i ∘ ε = m ∘ (id ⊗ S) ∘ Δ`, where `m` is the multiplication `a ⊗ b ↦ a b`,
`Δ` the comultiplication, `ε` the counit and `i` the unit map `c ↦ c • 1`. A bialgebra with an
antipode is a Hopf algebra; no inverse of `S` is asked for. Wider than a ground field: `R` may be
any commutative semiring and `A` any semiring that is a bialgebra over it.
See more: egno-tensor-categories p.111
See more: cdm-vassiliev-book p.481 -/
def IsAntipode (S : A →ₗ[R] A) : Prop :=
  LinearMap.mul' R A ∘ₗ S.rTensor A ∘ₗ comul = Algebra.linearMap R A ∘ₗ counit ∧
    LinearMap.mul' R A ∘ₗ S.lTensor A ∘ₗ comul = Algebra.linearMap R A ∘ₗ counit

end LinearMap
