/-
Quantum divided powers.
-/
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Canon.QuantumGroup.QNumber

/-!
# Quantum divided powers

For a unit `v` of a commutative ring `k` (in the sources a field such as `ℚ(q)`, or a ring of
power series) and an element `x` of a `k`-algebra, the `n`-th quantum divided power is
`x^(n) = x^n / [n]_v!`, where `[n]_v!` is the quantum factorial.  The divided powers `E_i^(n)`,
`F_i^(n)` of the generators of a quantum group (taken at `v = q ^ d i`) generate Lusztig's
integral forms; see `Canon.QuantumGroup.IntegralForm`.

## Main definition

* `QuantumGroup.dividedPowerB v x n`: the divided power `x^(n)`.
-/

namespace QuantumGroup

/-- The `n`-th quantum divided power `x^(n) = x^n / [n]_v!` of an element `x` of an algebra `U`
over a commutative ring `k`, where `v` is a unit of `k` and `[n]_v!` is the quantum factorial.
In a quantum group the divided powers of the generators are
`E_i^(n) = dividedPowerB (q ^ d i) (E i) n`, and likewise for the `F i`.

See more: sawin-roots-of-unity p.6
See more: khovanov-lauda-iii p.6
See more: lauda-categorification-quantum-sl2 p.9
Convention: the quantum factorial is inverted with `Ring.inverse`, its inverse when it is a unit of `k` and `0` otherwise; over a field the value is `0` exactly when the quantum factorial vanishes, which needs `v` to be a root of unity, whereas in the sources `v` is an indeterminate. -/
noncomputable def dividedPowerB {k U : Type*} [CommRing k] [Semiring U] [Algebra k U] (v : kˣ)
    (x : U) (n : ℕ) : U :=
  Ring.inverse (qFactorial v n) • x ^ n

end QuantumGroup
