import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The Cartan datum of `𝔰𝔩₂`

## Main definitions

* `QuantumGroup.CartanDatum.slTwo`: the datum of type `A₁`, whose quantum group is `U_q(𝔰𝔩₂)`.
-/

namespace QuantumGroup

/-- The Cartan datum of `𝔰𝔩₂`, of type `A₁`: one simple root `α`, the Cartan matrix `(2)` and the
symmetrizer `1`, so that `α · α = 2`.  The quantum group `Uq` at this datum and the root lattice
`ℤ α` is `U_q(𝔰𝔩₂)`, with `K E K⁻¹ = q² E`.

See more: egno-tensor-categories p.118
See more: egno-tensor-categories p.120 -/
def CartanDatum.slTwo : CartanDatum (Fin 1) :=
  CartanDatum.typeA 1

end QuantumGroup
