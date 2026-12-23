import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Comatrices

A comatrix over a coalgebra is a square matrix whose comultiplication is the product of matrices
and whose counit is the identity matrix. It is the same thing as a comodule with a chosen finite
basis: the entries are the matrix elements of the comodule.

## Main definitions

* `Published.Hopf.IsComatrix`: comatrices.
* `Published.Hopf.coefficientMatrix`: the matrix of coefficients of a right comodule in a basis. For
  the coalgebra as a comodule over itself this is the matrix `M` with `Δ e_j = ∑ i, e_i ⊗ M i j`.

## See more

* A. Klimyk, K. Schmüdgen, *Quantum groups and their representations* (1997)
-/

open Coalgebra TensorProduct

namespace Published.Hopf

variable (R : Type*) {C M ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [Coalgebra R C] [AddCommMonoid M] [Module R M]

/-- A square matrix `X` with entries in a coalgebra is a *comatrix*, also called a matrix
corepresentation or a multiplicative matrix, if `Δ (X i j) = ∑ k, X i k ⊗ X k j` and
`ε (X i j) = δ i j` for all `i` and `j`.

See more: lauve-taft-left-quantum-groups p.3
See more: lauve-taft-left-quantum-groups p.2 -/
structure IsComatrix [Fintype ι] [DecidableEq ι] (X : Matrix ι ι C) : Prop where
  /-- The comultiplication of an entry is an entry of the product of `X` with itself. -/
  comul_apply : ∀ i j, comul (R := R) (X i j) = ∑ k, X i k ⊗ₜ[R] X k j
  /-- The counit of `X` is the identity matrix. -/
  map_counit : X.map (counit (R := R)) = 1

variable {R}

/-- The *matrix of coefficients* of a right comodule `P` in a basis `b`. Its entry at `i` and `j` is
the matrix element of `P` at the `i`-th coordinate and the `j`-th basis vector, so that the coaction
sends `b j` to the sum of the `b i ⊗ coefficientMatrix P b i j`.

See more: egno-tensor-categories p.34 -/
noncomputable def coefficientMatrix (P : RightComodule R C M) (b : Module.Basis ι R M) :
    Matrix ι ι C :=
  Matrix.of fun i j => P.matrixElement (b.coord i) (b j)

end Published.Hopf
