/-
Quantum divided powers of the signed Chevalley generators of a quantum group.
-/
import Canon.QuantumGroup.Basic
import Canon.QuantumGroup.DividedPower

/-!
# The quantum divided powers `E_{εi}^(a)`

In the quantum group `U` of a root datum the Chevalley generators attached to an index `i` are
written with a sign: `E_{+i} = E_i` and `E_{-i} = F_i`.  The quantum divided power of `E_{εi}` is
the element `E_{εi}^(a) = E_{εi}^a / [a]_i!` of `U`, where `[a]_i!` is the quantum factorial at
`q_i = q ^ d i`.

## Main definition

* `QuantumGroup.Uq.signedDividedPower k q R ε i a`: the element `E_{εi}^(a)` of `U`.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The quantum divided power `E_{εi}^(a) = E_{εi}^a / [a]_i!` of a signed Chevalley generator of
the quantum group `U`: here `E_{+i} = E_i` and `E_{-i} = F_i`, the sign `ε` is a unit of `ℤ`
(`1` for `+`, `-1` for `-`), and `[a]_i! = [a]_i [a - 1]_i ⋯ [1]_i` is the quantum factorial in the
quantum integers attached to `i`, those at `q_i = q ^ d i`, where `d i = (i · i) / 2`.

See more: khovanov-lauda-iii p.11
See more: khovanov-lauda-iii p.10
See more: khovanov-lauda-iii p.11
Convention: the quantum group is `QuantumGroup.Uq`, over any field `k` and unit `q` (the source has `ℚ(q)` and its indeterminate) and for any lattice data of the Cartan datum, of which a root datum is a case; if `[a]_i! = 0` in `k`, which the indeterminate excludes, the value is `0`; the product `E_{εi}^(a) 1_λ` in the modified form `U̇`, of left weight `λ + ε a i_X`, is the element `QuantumGroup.AUdot.divWord` of the one-letter sequence `[(ε, i, a)]`. -/
noncomputable def signedDividedPower (ε : ℤˣ) (i : I) (a : ℕ) : Uq k q R :=
  dividedPowerB (q ^ C.d i) (if ε = 1 then E k q R i else F k q R i) a

end Uq

end QuantumGroup
