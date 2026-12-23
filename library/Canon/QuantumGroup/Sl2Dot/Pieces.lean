import Canon.QuantumGroup.Sl2Dot

/-!
# The pieces of the canonical basis of `U̇(sl₂)`

Lusztig's canonical basis `Ḃ` of the idempotented form `U̇` of quantum `sl₂` is cut into pieces by
the weights on the two sides: for integers `m` and `n` the piece `ₘḂₙ` consists of the elements of
`Ḃ` that lie in the weight space `1_m U̇ 1_n`.

## Main definition

* `QuantumGroup.IdempotentedSl2.canonicalBasisPiece m n`: the piece `ₘḂₙ = Ḃ ∩ 1_m U̇ 1_n`.
-/

namespace QuantumGroup.IdempotentedSl2

open QuantumGroup.Sl2Dot

/-- The piece `ₘḂₙ` of Lusztig's canonical basis `Ḃ` of `U̇`, for integers `m` and `n`: the set of
the elements of `Ḃ` that lie in the weight space `1_m U̇ 1_n`, that is, that are of the form
`1_m y 1_n` for some `y` in `U̇`.

See more: lauda-categorification-quantum-sl2 p.11
Convention: the left index `m` is the weight of the idempotent on the left and the right index `n` that of the idempotent on the right; elements of `U̇` are compared inside the unital algebra `Uext` in which `U̇` is realised. -/
def canonicalBasisPiece (m n : ℤ) : Set integralForm :=
  {x | x ∈ canonicalBasis ∧ ∃ y : Udot, Udot.incl (x : Udot) = idem m * Udot.incl y * idem n}

end QuantumGroup.IdempotentedSl2
