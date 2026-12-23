/-
The box tensor product of a type DA bimodule and a type DD bimodule.
-/
import Canon.BorderedKnot.Bimodule
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Type DA bimodules acting on type DD bimodules

A type DD bimodule over the algebras `B(m₁, k₁, S₁)` and `B(m, k, S)` of two slices is a type D
structure over their tensor product: finitely many generators, each with a state for either algebra,
and a matrix over the tensor product which has the coefficient of `z` in `δ¹ y` at `(y, z)`.  The
tensor product with a type DA bimodule over the first algebra has such a matrix again.

## Main definitions

* `Published2.DDBimodule.boxMatrix X left right δ`: the matrix of the box tensor product of the
  type DA bimodule `X` with the type DD bimodule of the matrix `δ`.
-/

namespace Published2.DDBimodule

open BorderedKnot SliceAlgebra
open scoped TensorProduct

variable {m₂ k₂ m₁ k₁ m k : ℕ} {S₂ S₁ S : Finset ℕ}

open Classical in
/-- The coefficient of a pure element of the first algebra in an element of the tensor product of
two algebras; it lies in the second algebra. -/
noncomputable def coefficient (b : PureElement m₁ k₁ S₁) :
    SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra m k S :=
  TensorProduct.lift (extend fun a => if a = b then LinearMap.id else 0)

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- The part of the iterates of `δ¹` which puts out the elements `bs` in the first algebra, with
the elements put out in the second one multiplied: at `(y, z)` the coefficient of `z` in the image
of `y`. -/
noncomputable def iterate (right : G → IdemState m k)
    (δ : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S))
    (bs : List (PureElement m₁ k₁ S₁)) : Matrix G G (SliceAlgebra m k S) :=
  Matrix.diagonal (fun y => idempotent (right y)) * (bs.map fun b => δ.map (coefficient b)).prod

/-- The structure matrix of the box tensor product `X ⊠ Y`, where `Y` is the type DD bimodule with
the matrix `δ` and the states `left` and `right` of its generators.  The generators are the pairs
with the same state in the middle.  The operations of `X` take as inputs the sequences of elements
which the iterates of `δ¹` put out in the first algebra, and the elements put out in the second
algebra are multiplied in their order.

See more: ozsvath-szabo-kauffman-states-bordered p.19
Convention: the inputs are basis elements, and the empty product is the idempotent of the generator; an infinite sum has the value 0, as in `BorderedKnot.DAOperations.box`. The formula needs only the matrix of `Y`, not its structure equation. -/
noncomputable def boxMatrix (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (left : G → IdemState m₁ k₁)
    (right : G → IdemState m k)
    (δ : Matrix G G (SliceAlgebra m₁ k₁ S₁ ⊗[ZMod 2] SliceAlgebra m k S)) :
    Matrix {p : X.Gen × G // X.right p.1 = left p.2} {p : X.Gen × G // X.right p.1 = left p.2}
      (SliceAlgebra m₂ k₂ S₂ ⊗[ZMod 2] SliceAlgebra m k S) :=
  fun p q => ∑ᶠ bs : List (PureElement m₁ k₁ S₁),
    X.op p.1.1 bs q.1.1 ⊗ₜ iterate right δ bs p.1.2 q.1.2

end Published2.DDBimodule
