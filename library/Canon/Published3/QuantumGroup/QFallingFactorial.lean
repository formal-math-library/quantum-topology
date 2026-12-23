/-
The quantum falling factorial.
-/
import Canon.QuantumGroup.QNumber

/-!
# The quantum falling factorial

## Main definition

* `Published3.QuantumGroup.qFallingFactorial v x j`: the product `[x] [x - 1] ⋯ [x - j + 1]` of `j`
  consecutive quantum integers.
-/

namespace Published3.QuantumGroup

/-- The **quantum falling factorial** `[x] [x - 1] ⋯ [x - j + 1]` of an integer `x`, the product of
the `j` consecutive quantum integers from `[x]` downwards; for `j = 0` it is `1`.  Here
`[n] = (v^n - v^(-n)) / (v - v⁻¹)` for a unit `v` of a commutative ring.

Original citation: Kac, Cheung, Quantum Calculus.
See more: standard notion (Voigt and Yuncken, Complex semisimple quantum groups and representation theory,
arXiv:1705.05661, §2.1: falling factorials of quantum integers, here the symmetric ones; Andersen,
Stroppel and Tubbenhauer, Cellular structures using U_q-tilting modules, arXiv:1503.00224; Riche,
Lectures on modular representation theory of reductive algebraic groups, Remark 2.2)
See more: robert-wagner-closed-formula-evaluation p.32
Convention: the numerator of the quantum binomial coefficient `[x choose j]` of the second source, whose denominator is `[j] [j - 1] ⋯ [1]`. -/
def qFallingFactorial {R : Type*} [CommRing R] (v : Rˣ) (x : ℤ) (j : ℕ) : R :=
  ∏ i ∈ Finset.range j, _root_.QuantumGroup.qInt v (x - i)

end Published3.QuantumGroup
