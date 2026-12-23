/-
The Wigner 6j-symbols and their quantum analogues in the unitary normalisation.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# 6j-symbols in the unitary normalisation

Racah's formula with a real factorial: the ordinary one gives the classical Wigner `6j`-symbol of
`SU(2)`, the one built on `[m] = sin (π m / r) / sin (π / r)` the quantum `6j`-symbol at the
level `r`.  Both are real, and differ from `QuantumGroup.spinSixJSymbol` at `q^{1/2} = 1`, resp.
`q^{1/2} = e^{π i / r}`, by the unit `i^{-2(j₀ + ⋯ + j₅)}`.

## Main definitions

* `QuantumGroup.wignerSixJ`: the classical `6j`-symbol.
* `QuantumGroup.unitarySixJ`: the quantum `6j`-symbol at a level.
-/

noncomputable section

open Finset

namespace QuantumGroup

/-- Racah's formula in the real factorial `fact`: the four square roots
`√(fact (a+b-c) fact (a-b+c) fact (-a+b+c) / fact (a+b+c+1))` of the faces `(0,1,2)`, `(0,4,5)`,
`(3,1,5)`, `(3,4,2)` times the alternating sum over `z` from the largest face sum to the least
of the three sums over two pairs of opposite edges. -/
def racahFormula (fact : ℕ → ℝ) (j : Fin 6 → ℚ) : ℝ :=
  let triangle := fun a b c : ℚ => √(fact ⌊a + b - c⌋₊ * fact ⌊a - b + c⌋₊ *
    fact ⌊-a + b + c⌋₊ / fact (⌊a + b + c⌋₊ + 1))
  let T : Fin 4 → ℕ := ![⌊j 0 + j 1 + j 2⌋₊, ⌊j 0 + j 4 + j 5⌋₊, ⌊j 3 + j 1 + j 5⌋₊,
    ⌊j 3 + j 4 + j 2⌋₊]
  let Q : Fin 3 → ℕ := ![⌊j 0 + j 1 + j 3 + j 4⌋₊, ⌊j 0 + j 2 + j 3 + j 5⌋₊,
    ⌊j 1 + j 2 + j 4 + j 5⌋₊]
  triangle (j 0) (j 1) (j 2) * triangle (j 0) (j 4) (j 5) * triangle (j 3) (j 1) (j 5) *
      triangle (j 3) (j 4) (j 2) *
    ∑ z ∈ Icc (max (max (T 0) (T 1)) (max (T 2) (T 3))) (min (Q 0) (min (Q 1) (Q 2))),
      (-1) ^ z * fact (z + 1) / ((∏ a, fact (z - T a)) * ∏ b, fact (Q b - z))

/-- The classical Wigner `6j`-symbol `{j₀ j₁ j₂; j₃ j₄ j₅}` of six spins, by Racah's formula at
`q = 1`, where `[n]` becomes `n`.  The spin `j` labels the irreducible representation of `SU(2)` of
dimension `2 j + 1`.  It is meant for admissible 6-tuples of half-integers,
`QuantumGroup.IsAdmissibleSpinTuple`; there the sum runs over all integers for which the seven
arguments of factorials are non-negative.

See more: taylor-woodward-6j-symbols-u p.15
See more: taylor-woodward-6j-symbols-u p.12
Convention: spins `j`, half of the label `a = 2 j` of the representation of dimension `a + 1`, with the sign of the classical symbols (p.13 there); any six rationals; outside the admissible 6-tuples, a default: arguments of factorials become integer parts, `0` if negative. -/
def wignerSixJ (j : Fin 6 → ℚ) : ℝ := racahFormula (fun n => (n.factorial : ℝ)) j

/-- The quantum factorial `[n]! = [1] [2] ⋯ [n]` at the level `r`, with
`[m] = sin (π m / r) / sin (π / r)`; it is `1` for `n = 0`. -/
def sineFactorial (r n : ℕ) : ℝ :=
  ∏ m ∈ range n, Real.sin (Real.pi * (m + 1) / r) / Real.sin (Real.pi / r)

/-- The quantum `6j`-symbol `{j}_r` at the level `r` in the unitary (Racah–Wigner) normalisation:
Racah's formula in the factorials of `[m] = sin (π m / r) / sin (π / r)`, with positive square
roots and without the power of `i` of `QuantumGroup.spinSixJSymbol`.  It is meant for `r ≥ 3` and
`r`-admissible 6-tuples, where every factorial that occurs in a denominator is positive.

See more: taylor-woodward-6j-symbols-u p.15
See more: taylor-woodward-6j-symbols-u p.12
Convention: Taylor–Woodward's sign, that of the classical symbols (p.13 there): no power of `√-1`, so Costantino's symbol is this times `(√-1)^(-2∑j)`; `q = e^{π i/r}`; any level and rationals; elsewhere a default: integer parts, `0` if negative; a vanishing denominator or negative radicand gives `0`. -/
def unitarySixJ (r : ℕ) (j : Fin 6 → ℚ) : ℝ := racahFormula (sineFactorial r) j

end QuantumGroup
