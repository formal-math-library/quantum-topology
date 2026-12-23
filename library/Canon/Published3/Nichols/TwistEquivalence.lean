/-
Twist-equivalent braidings of diagonal type.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Units.Basic

/-!
# Twist-equivalent braidings of diagonal type

A braiding of diagonal type is given by a basis `x i` of a vector space and a matrix of nonzero
scalars `q i j`, with `c (x i ⊗ x j) = q i j • (x j ⊗ x i)`.  Twisting the braiding by a bilinear
form changes `q i j` and `q j i`, but neither their product nor the entries `q i i`.

## Main definition

* `Published3.Nichols.IsTwistEquivalent q q'`: twist-equivalence of two braiding matrices.
-/

namespace Published3.Nichols

variable {I k : Type*} [Field k]

/-- Two braidings of diagonal type with the matrices `(q i j)` and `(q' i j)` are
**twist-equivalent** when `q i i = q' i i` for all `i` and `q i j * q j i = q' i j * q' j i` for
all `i` and `j`.

See more: andruskiewitsch-schneider-pointed-hopf p.26
Convention: the two matrices of nonzero scalars have the same index type, which may be infinite; for finite index types this says that the two braided vector spaces have the same dimension. -/
def IsTwistEquivalent (q q' : I → I → kˣ) : Prop :=
  (∀ i, q i i = q' i i) ∧ ∀ i j, q i j * q j i = q' i j * q' j i

end Published3.Nichols
