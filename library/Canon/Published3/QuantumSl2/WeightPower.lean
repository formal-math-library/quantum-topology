/-
Powers of the Cartan element on weight modules of quantum `sl₂`.
-/
import Canon.QuantumSl2.WeightModule

/-!
# Powers of the Cartan element on weight modules of quantum `sl₂`

On a weight module of the quantum group `U_q(sl₂)` the generator `K` is the operator `q ^ H`, where
`H` multiplies every vector by its weight. The operators `u ^ H` make sense for every unit `u`.

## Main definitions

* `Published3.QuantumSl2.weightPower X u`: the operator `u ^ H` on the weight module `X`.
* `Published3.QuantumSl2.unknotBracket X`: the trace of `(-q) ^ H`, which is the value of the unknot
  coloured by `X` in the normalisation of the Kauffman bracket.
-/

namespace Published3.QuantumSl2

open _root_.QuantumSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The operator `u ^ H` on a weight module of the quantum group `U_q(sl₂)`, for a unit `u` of the
ground field: it multiplies the vectors of weight `w` by `u ^ w`. For `u = q ^ n` it is the action
of `K ^ n`, and for a square root `u` of `q` it is a square root of the action of `K`.

See more: park-large-color-r p.4
See more: egno-tensor-categories p.119 -/
def weightPower (X : WeightModuleB q) (u : kˣ) : Matrix X.ι X.ι k :=
  Matrix.diagonal fun i => ((u ^ X.wt i : kˣ) : k)

/-- The value of the unknot coloured by a weight module `X` of the quantum group `U_q(sl₂)`, in the
normalisation of the Kauffman bracket: the sum of the powers `(-q) ^ w` over the weights `w` of a
weight basis of `X`. On the irreducible module of highest weight `n` it is `(-1) ^ n [n + 1]`.

See more: gmw-integral-bases-tqft p.11
Convention: the variable of the bracket is a square root `A` of `q`, so that the unknot coloured by the fundamental module has the value `-A ^ 2 - A ^ (-2)`. -/
def unknotBracket (X : WeightModuleB q) : k :=
  Matrix.trace (weightPower X (-q))

end Published3.QuantumSl2
