import Canon.Anyon.MeasurementOnly.Charge

/-!
# Pairs created from the vacuum

A simple object `a` of a C*-fusion category and its dual `a*` are paired by two coevaluations whose
adjoints are the evaluations: a standard solution of the conjugate equations. Scaled to length one,
the coevaluations are the states of a particle and its antiparticle created from the vacuum.

## Main definitions

* `Published.Anyon.exactPairing p`: the exact pairing of `a` and `a*` given by a unitary dual `p`.
* `Published.Anyon.pairState p`: the state `|a, a*; 0⟩` of a pair created from the vacuum.
* `Published.Anyon.conjPairState p`: the state `|a*, a; 0⟩` of the pair in the other order.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open _root_.Anyon (UnitaryDual)

namespace Published.Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a]

/-- The exact pairing of a simple object `a` with its unitary dual `a*`: the coevaluation is
`coev : 𝟙 ⟶ a ⊗ a*`, and the evaluation `a* ⊗ a ⟶ 𝟙` is the adjoint of the other coevaluation
`coev' : 𝟙 ⟶ a* ⊗ a`. In the notation of the conjugate equations `r = coev'` and `r̄ = coev`, and
the triple `(a*, r, r̄)` is a standard solution of these equations.

See more: muger-subfactors-categories-i p.11; muger-subfactors-categories-i p.12; entries p.11736 -/
@[reducible]
def exactPairing (p : UnitaryDual a) : ExactPairing a p.dual where
  coevaluation' := p.coev
  evaluation' := dagger p.coev'
  coevaluation_evaluation' := p.zigzag_dual
  evaluation_coevaluation' := p.zigzag

/-- The state `|a, a*; 0⟩` of a particle of charge `a` and its antiparticle, created as a pair from
the vacuum: the coevaluation `𝟙 ⟶ a ⊗ a*` divided by the square root of the quantum dimension of
`a`, which makes it a unit state.

See more: bfn-measurement-only-topological p.3 -/
noncomputable def pairState (p : UnitaryDual a) : 𝟙_ C ⟶ a ⊗ p.dual :=
  (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev

/-- The state `|a*, a; 0⟩` of an antiparticle and a particle of charge `a`, in this order, created as
a pair from the vacuum: the coevaluation `𝟙 ⟶ a* ⊗ a` divided by the square root of the quantum
dimension of `a`.

See more: bfn-measurement-only-topological p.3
Convention: the source fixes the two states up to phases; here the phase of this state is tied to that of `pairState` by the zigzag identity, so that the source's ϰ_a is 1. -/
noncomputable def conjPairState (p : UnitaryDual a) : 𝟙_ C ⟶ p.dual ⊗ a :=
  (((Real.sqrt p.dim)⁻¹ : ℝ) : ℂ) • p.coev'

end Published.Anyon
