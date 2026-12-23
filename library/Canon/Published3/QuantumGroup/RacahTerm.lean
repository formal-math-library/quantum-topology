/-
Reciprocals of quantum factorials of integers, and the summands of Racah's sum.
-/
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# The summands of Racah's sum

Quantum `6j`-symbols are given by an alternating sum of quotients of quantum factorials, over the
integers `z` for which all the factorials in the denominator have non-negative arguments.  If the
reciprocal factorial of a negative integer is read as `0`, then the sum may run over all natural
numbers, and recurrences between such sums need no care about their ends.

## Main definitions

* `Published3.reciprocalFactorial`: the reciprocal of a quantum factorial.
* `Published3.racahTerm`: the summands of Racah's sum.
-/

namespace Published3

variable {k : Type*} [Field k]

/-- The **reciprocal quantum factorial** `1 / [n]!` of an integer `n`, for the balanced quantum
integers of `q`.  It is `0` for negative `n`, so that in a sum of quotients of factorials only those
terms remain in which the factorials below have non-negative arguments.

See more: costantino-6j-hyperbolic-volume p.7
Convention: `q` is any unit of any field, the source's `q^{1/2}`; where `[n]! = 0`, at a root of unity, the value is `0`. -/
noncomputable def reciprocalFactorial (q : kˣ) (n : ℤ) : k :=
  if 0 ≤ n then (balancedFactorial q n.toNat)⁻¹ else 0

/-- The **term of Racah's sum** with the number `z`, for four lower parameters `T a`, which belong
to the faces of a tetrahedron, and three upper ones `Q b`, which belong to its quadrilaterals:
`(-1) ^ z [z + 1]!` divided by the four factorials `[z - T a]!` and the three factorials
`[Q b - z]!`. It is `0` unless `T a ≤ z ≤ Q b` for all `a` and `b`.

See more: costantino-6j-hyperbolic-volume p.7
See more: taylor-woodward-6j-symbols-u p.15
Convention: the parameters are any integers, those of the sources being sums of colours; `q` is any unit of any field, the first source's `q^{1/2}`; a vanishing factorial in the denominator gives `0`. -/
noncomputable def racahTerm (q : kˣ) (T : Fin 4 → ℤ) (Q : Fin 3 → ℤ) (z : ℕ) : k :=
  (-1) ^ z * balancedFactorial q (z + 1) *
    ((∏ a, reciprocalFactorial q (z - T a)) * ∏ b, reciprocalFactorial q (Q b - z))

end Published3
