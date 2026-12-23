import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Skew derivations of the free algebra of a diagonal braiding

A braiding of diagonal type on a vector space with basis `x i` is given by a matrix `q` of units: it
sends `x i ⊗ x j` to `q i j • x j ⊗ x i`. The free algebra on the `x i`, the tensor algebra of the
space, then has skew derivations, which take off one generator at the right or at the left end.

## Main definitions

* `Published3.Nichols.rightDerivation q i`, `Published3.Nichols.leftDerivation q i`: the skew
  derivations.
* `Published3.Nichols.wordDerivation q w`: the right skew derivations along a word, one after the
  other.
-/

namespace Published3.Nichols

variable {k I : Type*} [Field k]

/-- The automorphism of the free algebra that multiplies every generator `x j` by the unit `c j`. -/
def rescale (c : I → kˣ) : FreeAlgebra k I →ₐ[k] FreeAlgebra k I :=
  FreeAlgebra.lift k fun j => (c j : k) • FreeAlgebra.ι k j

variable [DecidableEq I]

/-- The **right skew derivation** `∂ i` of the free algebra for the braiding matrix `q`: the linear
map with `∂ i (x j) = δ i j` and `∂ i (a b) = a (∂ i b) + (∂ i a) (σ i b)`, where `σ i` is the
automorphism with `x j ↦ q i j • x j`. It is the upper right entry of the homomorphism to the
`2 × 2` matrices which sends `x j` to the matrix with the rows `x j`, `δ i j` and `0`, `σ i (x j)`.

See more: lentner-frobenius-homomorphism-lusztig p.7 -/
def rightDerivation (q : I → I → kˣ) (i : I) : FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  Matrix.entryLinearMap k (FreeAlgebra k I) 0 1 ∘ₗ
    (FreeAlgebra.lift k fun j => !![FreeAlgebra.ι k j, if i = j then 1 else 0;
      0, rescale (q i) (FreeAlgebra.ι k j)]).toLinearMap

/-- The **left skew derivation** `∂' i` of the free algebra for the braiding matrix `q`, the mirror
image of the right one: the linear map with `∂' i (x j) = δ i j` and
`∂' i (a b) = (∂' i a) b + (σ' i a) (∂' i b)`, where `σ' i` is the automorphism with
`x j ↦ q j i • x j`.

See more: standard textbooks
Convention: if the braided coproduct of `a` has the parts `∑ (∂ i a) ⊗ x i` and `∑ x i ⊗ (∂' i a)`, then `∂ i` is the right and `∂' i` the left skew derivation. -/
def leftDerivation (q : I → I → kˣ) (i : I) : FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  Matrix.entryLinearMap k (FreeAlgebra k I) 0 1 ∘ₗ
    (FreeAlgebra.lift k fun j => !![rescale (q · i) (FreeAlgebra.ι k j), if i = j then 1 else 0;
      0, FreeAlgebra.ι k j]).toLinearMap

/-- The **skew derivation along a word** `w = i₁ … iₙ`, the composition of the right skew
derivations `∂ i₁ ∘ ⋯ ∘ ∂ iₙ`. The last letter acts first.

See more: standard textbooks -/
def wordDerivation (q : I → I → kˣ) (w : List I) : FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  (w.map (rightDerivation q) : List (Module.End k (FreeAlgebra k I))).prod

end Published3.Nichols
