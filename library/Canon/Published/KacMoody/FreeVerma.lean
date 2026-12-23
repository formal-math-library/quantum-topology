/-
The action of the auxiliary Lie algebra of a matrix on a free associative algebra.
-/
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The action of the auxiliary Lie algebra on the free algebra

Let `A` be a matrix over a commutative ring `k`, indexed by a set `I`.  The auxiliary Lie algebra
of `A` has generators `e i`, `f i`, `h i` and the relations `[e i, f j] = δ_ij h i`,
`[h i, h j] = 0`, `[h i, e j] = A i j e j`, `[h i, f j] = -A i j f j`, without those of Serre.
For given scalars `μ i` it acts on the free associative algebra with generators `x i` with highest
weight vector `1`: `f i` multiplies by `x i` from the left, `h i` acts by
`Published.KacMoody.cartanOperator A μ i` and `e i` by `Published.KacMoody.raisingOperator A μ i`.
-/

namespace Published.KacMoody

variable {I k : Type*} [CommRing k]

/-- The action of the element `h i` on the free algebra: the word `x j₁ ⋯ x jₙ` is an eigenvector
with the eigenvalue `μ i - A i j₁ - ⋯ - A i jₙ`. -/
noncomputable def cartanOperator (A : Matrix I I k) (μ : I → k) (i : I) :
    FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  (FreeAlgebra.basisFreeMonoid k I).constr k fun w =>
    (μ i - (w.toList.map (A i)).sum) • FreeAlgebra.basisFreeMonoid k I w

/-- The value of the raising operator on a word, by induction on its length: `0` on the empty word,
and `e i (x j w) = δ_ij h i (w) + x j (e i (w))`. -/
noncomputable def raiseWord [DecidableEq I] (A : Matrix I I k) (μ : I → k) (i : I) :
    List I → FreeAlgebra k I
  | [] => 0
  | j :: w =>
    (if i = j then cartanOperator A μ i (w.map (FreeAlgebra.ι k)).prod else 0) +
      FreeAlgebra.ι k j * raiseWord A μ i w

/-- The raising operator `e i` on the free associative algebra with generators `x j`, `j ∈ I`, for
a matrix `A` and a highest weight with the values `μ j` at the `h j`: the linear operator with
`e i (1) = 0` and `e i (x j a) = δ_ij h i (a) + x j (e i (a))`, where `h i` acts on a word
`x j₁ ⋯ x jₙ` by the scalar `μ i - A i j₁ - ⋯ - A i jₙ`.  With the operators `h i` and the left
multiplications `f j` by the `x j` it makes the free algebra a representation of the auxiliary Lie
algebra of `A`.

See more: standard notion (Etingof, Lie groups and Lie algebras, arXiv:2201.09397, proof of Lemma 24.3)
Convention: the matrix `A` and the weight `μ` have entries in any commutative ring, and `A i j` is the value of the simple root `j` at `h i`. -/
noncomputable def raisingOperator [DecidableEq I] (A : Matrix I I k) (μ : I → k) (i : I) :
    FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  (FreeAlgebra.basisFreeMonoid k I).constr k fun w => raiseWord A μ i w.toList

end Published.KacMoody
