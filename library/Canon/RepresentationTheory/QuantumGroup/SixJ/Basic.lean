import Canon.RepresentationTheory.QuantumGroup.Verma
import Canon.Analysis.SpecialFunctions.Dilogarithm
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Complex


noncomputable section

open Real

namespace QuantumGroup

def IsTuraevViroRoot (r : ℕ) (q : ℂˣ) : Prop := IsPrimitiveRoot (q ^ 2) r

def turaevViroRoot (r : ℕ) : ℂˣ := Units.mk0 (Complex.expPrimitiveRoot r) (Complex.exp_ne_zero _)

def IsAdmissibleSpinTriple (b₀ b₁ b₂ : ℚ) : Prop :=
  (∃ n₀ n₁ n₂ : ℕ, 2 * b₀ = n₀ ∧ 2 * b₁ = n₁ ∧ 2 * b₂ = n₂) ∧
    b₂ ≤ b₀ + b₁ ∧ b₁ ≤ b₀ + b₂ ∧ b₀ ≤ b₁ + b₂ ∧ ∃ n : ℕ, b₀ + b₁ + b₂ = n





def turaevViroColors (r : ℕ) : Finset ℕ := (Finset.range (r - 2)).filter Even

def IsAdmissibleTuraevViroTriple (r a b c : ℕ) : Prop :=
  a ∈ turaevViroColors r ∧ b ∈ turaevViroColors r ∧ c ∈ turaevViroColors r ∧
    a + b + c ≤ 2 * (r - 2) ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

/-- The colours at the level `r`: the integers from `0` to `r - 2`. -/
def levelColors (r : ℕ) : Finset ℕ := Finset.range (r - 1)

/-- Three colours at the level `r` form an admissible triple when none of them exceeds the sum of
the other two, the sum of all three is even, and that sum is at most `2 (r - 2)`.

See more: detcherry-kalfagianni-yang-tv-volume p.8
Convention: `r` is any natural number, where the source takes `r ≥ 3`; for `r ≤ 1` there are no colours, hence no admissible triples. -/
def IsAdmissibleColorTriple (r i j k : ℕ) : Prop :=
  i ∈ levelColors r ∧ j ∈ levelColors r ∧ k ∈ levelColors r ∧
    k ≤ i + j ∧ i ≤ j + k ∧ j ≤ k + i ∧ Even (i + j + k) ∧ i + j + k ≤ 2 * (r - 2)

def colorWeight (q : ℂˣ) (i : ℕ) : ℂ := (-1) ^ i * balancedInt q ((i : ℤ) + 1)

def spinColors (r : ℕ) : Finset ℚ := (Finset.range (r - 1)).image fun n : ℕ => (n : ℚ) / 2

def spinWeight (q : ℂˣ) (i : ℚ) : ℂ := (-1) ^ ⌊2 * i⌋ * balancedInt q (⌊2 * i⌋ + 1)

def spinGlobalDimension (q : ℂˣ) (r : ℕ) : ℂ := ∑ i ∈ spinColors r, spinWeight q i ^ 2

def turaevViroZeta (r : ℕ) : ℝ := 2 * Real.sin (2 * π / r)

/-- The theta symbol `⟨i, j, k⟩` of three colours at the parameter `q`. Its meaning is the case of
an integer `r ≥ 3`, a `q` with `q ^ 2` of order `r`, and a triple with
`IsAdmissibleColorTriple r i j k`; there the three halved differences are exact natural numbers and
the denominator is not zero.

See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: no `r` and no admissibility is assumed; outside admissible triples the value is the same expression with halves rounded down, negative differences taken as `0` and division by zero giving `0`, a default without meaning in the source. -/
def thetaSymbol (q : ℂˣ) (i j k : ℕ) : ℂ :=
  (-1) ^ ((i + j + k) / 2) * (balancedFactorial q ((i + j - k) / 2) *
    balancedFactorial q ((j + k - i) / 2) * balancedFactorial q ((k + i - j) / 2)) /
      balancedFactorial q ((i + j + k) / 2 + 1)

end QuantumGroup
