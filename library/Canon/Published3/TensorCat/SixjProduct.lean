/-
The product of the families of vector spaces over a system of 6j-symbols.
-/
import Canon.Published3.TensorCat.SixjCat
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The tensor product of families over a system of 6j-symbols

The fusion rules of a system of 6j-symbols define a product of the families of finite-dimensional
vector spaces indexed by the labels.

## Main definitions

* `Published3.SixjSymbols.tensorObj`: the tensor product of two objects.
-/

open TensorProduct DirectSum

universe u w

namespace Published3.SixjSymbols

variable {k : Type u} [Field k] {M : Type w} [Fintype M] [DecidableEq M] {D : SixjSymbols k M}

instance instFiniteSpace (A : D.Cat) (a : M) : Module.Finite k (A.space a) :=
  A.finite a

/-- The tensor product `(A ⊗ B)_c = ⨁_{a, b} V_c^{ab} ⊗ A_a ⊗ B_b` of two objects. As the space
`V_c^{ab}` of splittings is given by a basis, this is the direct sum of a copy of `A_a ⊗ B_b` for
each basic splitting of `c` into two labels `a` and `b`.

See more: kitaev-anyons p.99 -/
def tensorObj (A B : D.Cat) : D.Cat where
  space c := ⨁ p : Σ a b, D.V a b c, A.space p.1 ⊗[k] B.space p.2.1

end Published3.SixjSymbols
