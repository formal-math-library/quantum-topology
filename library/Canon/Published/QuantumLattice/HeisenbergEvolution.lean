/-
The Heisenberg evolution of a Banach algebra of observables.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The Heisenberg evolution

In the Heisenberg picture of quantum mechanics the states stay fixed and the observables move: under
the Hamiltonian `H` the observable `a` has become `exp (i t H) a exp (-i t H)` at the time `t`.

## Main definitions

* `Published.QuantumLattice.heisenbergEvolution H t`: the automorphism
  `a ↦ exp (i t H) a exp (-i t H)` of the algebra of observables.
-/

namespace Published.QuantumLattice

/-- The *Heisenberg evolution* under the Hamiltonian `H`: at the time `t` it is the automorphism
`a ↦ exp (i t H) a exp (-i t H)` of the complex Banach algebra of observables, the conjugation by
the unit `exp (i t H)`.

See more: ogata-h-3-g p.4; hastings-michalakis-quantization-hall-conductance p.8
Convention: units with `ħ = 1`; `H` is any element of any complex Banach algebra, where the sources take a self-adjoint element of a C⋆-algebra. -/
noncomputable def heisenbergEvolution {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (H : A) (t : ℝ) : A ≃ₐ[ℂ] A :=
  letI := NormedAlgebra.restrictScalars ℚ ℂ A
  MulSemiringAction.toAlgEquiv ℂ A <| ConjAct.toConjAct <|
    @unitOfInvertible A _ _ (NormedSpace.invertibleExp ((Complex.I * t) • H))

end Published.QuantumLattice
