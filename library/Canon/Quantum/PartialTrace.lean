import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The partial trace on a system of sites

A system on a finite set `X` of sites has the Hilbert space `EuclideanSpace ℂ (∀ x, L x)`. For a
set `A` of sites this is the tensor product of the space of `A` and the space of the other sites,
and the partial trace over the other sites sends an operator on the system to one on the space of
`A`, here given by its matrix in the configurations on `A`.

## Main definitions

* `Quantum.partialTraceOut`: the partial trace over the sites outside a set of sites.
-/

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The partial trace of an operator `O` over the sites outside `A`: the matrix on the
configurations of `A` whose entry at `(a, b)` is the sum, over the configurations `z` of the sites
outside `A`, of the entry of `O` at the two configurations made of `a` with `z` and of `b` with
`z`. For the density operator of a state it is the reduced density matrix on `A`.

See more: standard textbooks -/
noncomputable def partialTraceOut (A : Finset X)
    (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
    Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ :=
  Matrix.of fun a b => ∑ z : ∀ i : {x // x ∉ A}, L i,
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O
      ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))
      ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (b, z))

end Quantum
