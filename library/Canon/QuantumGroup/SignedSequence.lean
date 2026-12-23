/-
Signed sequences with divided powers and their weights.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.NatInt

/-!
# Weights of signed sequences with divided powers

A signed sequence with divided powers over an index set `I` is a list of letters `(ε, i, a)`
with a sign `ε : ℤˣ`, an index `i : I` and an exponent `a : ℕ`; the letter stands for the
divided power `E_i^(a)` (`ε = 1`) or `F_i^(a)` (`ε = -1`) of a generator of a quantum group.
Given simple roots `α i` in an abelian group of weights, the weight of the sequence is the sum
of the `(a * ε) • α i`.

## Main definition

* `QuantumGroup.Udot.wtDiv α w`: the weight of the signed sequence with divided powers `w`.
-/

namespace QuantumGroup

namespace Udot

/-- The weight `ε₁ a₁ α_(i₁) + ⋯ + εₘ aₘ α_(iₘ)` of a signed sequence with divided powers
`w = [(ε₁, i₁, a₁), …, (εₘ, iₘ, aₘ)]`: the letter `(ε, i, a)`, which stands for the `a`-th divided
power of `E_i` (`ε = 1`) or of `F_i` (`ε = -1`), contributes `(a * ε) • α i`.

See more: khovanov-lauda-iii p.11
See more: khovanov-lauda-iii p.10
Convention: the signs `+`, `-` of the source are the units `1`, `-1` of `ℤ`; exponents `a = 0` are allowed and contribute nothing. -/
def wtDiv {I : Type*} {X : Type*} [AddCommGroup X] (α : I → X) (w : List (ℤˣ × I × ℕ)) : X :=
  (w.map fun s => ((s.2.2 : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2.1).sum

end Udot

end QuantumGroup
