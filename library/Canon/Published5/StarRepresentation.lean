/-
Representations of a ∗-ring by unbounded operators.
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Representations of a ∗-ring by unbounded operators

## Main definitions

* `Published5.IsStarRepresentation D ρ`: the operators `ρ a`, defined on the dense subspace `D` of a
  Hilbert space, are a closed ∗-representation of a ∗-ring.
-/

noncomputable section

namespace Published5

variable {A V : Type*} [Ring A] [StarRing A] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The operators `ρ a` on the subspace `D` of the Hilbert space `V` are a *∗-representation* of the
∗-ring `A`: `D` is dense, conjugate elements have adjoint operators, and `D` is complete for the
norms `x ↦ ‖ρ a x‖`, which is to say that it is the common domain of the closures of the operators
(`Published5.isStarRepresentation_iff_completeSpace`).

See more: fock-goncharov-quantum-dilogarithm p.2
Convention: for a ∗-ring, as the source's modular double is a tensor product over ℤ; an algebra over ℂ is not asked to act linearly. The maximal domain of definition is the common domain of the closures. -/
structure IsStarRepresentation [CompleteSpace V] (D : Submodule ℂ V) (ρ : A →+* Module.End ℂ D) :
    Prop where
  /-- The domain is dense. -/
  dense : Dense (D : Set V)
  /-- Conjugate elements have adjoint operators. -/
  inner_apply (a : A) (x y : D) : inner ℂ (ρ a x : V) (y : V) = inner ℂ (x : V) (ρ (star a) y : V)
  /-- The domain is that of the closures of all the operators. -/
  closure_domain_le : ⨅ a, (LinearPMap.mk D (D.subtype ∘ₗ ρ a)).closure.domain ≤ D

end Published5

end
