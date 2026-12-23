/-
The quantum group of `sl₂`, by generators and relations.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The quantum group `U_q(sl₂)`

For a field `k` and a unit `q` of `k` other than `1` and `-1`, the quantum group `U_q(sl₂)` is the
`k`-algebra on four generators `E`, `F`, `K`, `K⁻¹` in which `K⁻¹` is a two-sided inverse of `K`
and

`K E K⁻¹ = q² E`, `K F K⁻¹ = q⁻² F`, `E F - F E = (K - K⁻¹) / (q - q⁻¹)`.

## Main definitions

* `QuantumGroup.QuantumSlTwo q`: the algebra, as a quotient of the free algebra on four letters.
* `QuantumGroup.QuantumSlTwo.E`, `F`, `K`, `Kinv`: the four generators.

The universal property is `QuantumGroup.QuantumSlTwo.lift` of
`Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation`.
-/

universe u

namespace QuantumGroup

namespace QuantumSlTwo

variable {k : Type u} [Field k]

/-- The five defining relations of the quantum group of `sl₂` at `q`, on the free algebra with
generators `E = ι 0`, `F = ι 1`, `K = ι 2`, `K⁻¹ = ι 3`: `rel q a b` says that `a = b` is one of
them. -/
def rel (q : kˣ) (a b : FreeAlgebra k (Fin 4)) : Prop :=
  let E : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 0
  let F : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 1
  let K : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 2
  let K' : FreeAlgebra k (Fin 4) := FreeAlgebra.ι k 3
  (a = K * K' ∧ b = 1) ∨ (a = K' * K ∧ b = 1) ∨
  (a = K * E * K' ∧ b = (q : k) ^ 2 • E) ∨ (a = K * F * K' ∧ b = (q : k) ^ (-2 : ℤ) • F) ∨
  (a = E * F - F * E ∧ b = ((q : k) - (q : k)⁻¹)⁻¹ • (K - K'))

end QuantumSlTwo

/-- The quantum group `U_q(sl₂)` over a field `k`, for a unit `q` of `k`: the associative unital
`k`-algebra presented by four generators `E`, `F`, `K`, `K⁻¹` and the relations
`K K⁻¹ = 1 = K⁻¹ K`, `K E K⁻¹ = q² E`, `K F K⁻¹ = q⁻² F` and
`E F - F E = (K - K⁻¹) / (q - q⁻¹)`; that is, the quotient of the free algebra on the four letters
by the two-sided ideal that these relations generate.

See more: egno-tensor-categories p.118
Convention: the source takes `q` other than `1` and `-1`; for `q = 1` or `q = -1`, where `q - q⁻¹ = 0`, the last relation is read with `0⁻¹ = 0`, as `E F = F E`, and the algebra is then commutative and is not a quantum group. -/
def QuantumSlTwo {k : Type u} [Field k] (q : kˣ) : Type u :=
  RingQuot (QuantumSlTwo.rel q)
  deriving Ring, Algebra k

namespace QuantumSlTwo

variable {k : Type u} [Field k] (q : kˣ)

/-- The quotient map from the free algebra on the four letters onto the quantum group. -/
noncomputable def mk : FreeAlgebra k (Fin 4) →ₐ[k] QuantumSlTwo q :=
  RingQuot.mkAlgHom k (rel q)

/-- The generator `E` of the quantum group of `sl₂`. -/
noncomputable def E : QuantumSlTwo q :=
  mk q (FreeAlgebra.ι k 0)

/-- The generator `F` of the quantum group of `sl₂`. -/
noncomputable def F : QuantumSlTwo q :=
  mk q (FreeAlgebra.ι k 1)

/-- The generator `K` of the quantum group of `sl₂`. -/
noncomputable def K : QuantumSlTwo q :=
  mk q (FreeAlgebra.ι k 2)

/-- The generator `K⁻¹` of the quantum group of `sl₂`, the inverse of `K`. -/
noncomputable def Kinv : QuantumSlTwo q :=
  mk q (FreeAlgebra.ι k 3)

end QuantumSlTwo

end QuantumGroup
