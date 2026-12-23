/-
Coloured polynomials and the expansion step of the algorithm for q-characters.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# Coloured polynomials

The bookkeeping of the algorithm of Frenkel and Mukhin for q-characters: polynomials in the
variables `Y_{i,a}^{±1}` with non-negative coefficients in which every monomial carries, for each
node, the number of its copies that came from that node.

## Main definitions

* `QuantumAffine.Algorithm.ColouredPolynomial`: coefficients, with colours bounded by them.
* `QuantumAffine.Algorithm.ColouredPolynomial.IsAdmissibleAt`: admissible monomials.
* `QuantumAffine.Algorithm.State`: a coloured polynomial and the monomials expanded so far.
* `QuantumAffine.Algorithm.start`: one uncoloured monomial.
-/

namespace QuantumAffine.Algorithm

/-- A coloured polynomial: a polynomial in the variables `Y_{i,a}^{±1}` with non-negative
coefficients `s n`, together with a colouring `c i n ≤ s n` of each monomial `n` at each node `i`.

See more: frenkel-mukhin-combinatorics-q-characters p.25
Convention: a monomial is given by its exponents; one that does not occur has coefficient and colours zero. -/
structure ColouredPolynomial (I : Type*) where
  /-- The coefficients. -/
  s : (I × ℂˣ →₀ ℤ) →₀ ℕ
  /-- The colouring at each node. -/
  c : I → (I × ℂˣ →₀ ℤ) → ℕ
  /-- No colour exceeds the coefficient. -/
  c_le : ∀ i n, c i n ≤ s n

variable {I : Type*}

/-- A monomial of a coloured polynomial is admissible when it is dominant at every node at which
its colour is less than its coefficient.

See more: frenkel-mukhin-combinatorics-q-characters p.25
Convention: a monomial that does not occur is vacuously admissible. -/
def ColouredPolynomial.IsAdmissibleAt (P : ColouredPolynomial I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  ∀ i, P.c i m < P.s m → QuantumGroup.QuantumAffine.IsDominantAt i m

/-- A state of the algorithm: the coloured polynomial obtained so far and the monomials of it
that have been expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.26
Convention: a state records what a stage passes on to the next one and asks only that the expanded monomials occur; the stages are the states that runs reach. -/
structure State (I : Type*) extends ColouredPolynomial I where
  /-- The monomials expanded so far. -/
  done : Finset (I × ℂˣ →₀ ℤ)
  /-- The expanded monomials occur. -/
  done_occurs : ∀ n ∈ done, s n ≠ 0

/-- The algorithm starts with the monomial `top`, of coefficient one and with all colours zero,
nothing having been expanded.

See more: frenkel-mukhin-combinatorics-q-characters p.26 -/
noncomputable def start (top : I × ℂˣ →₀ ℤ) : State I where
  s := Finsupp.single top 1
  c _ _ := 0
  c_le _ _ := Nat.zero_le _
  done := ∅
  done_occurs _ h := absurd h (Finset.notMem_empty _)


end QuantumAffine.Algorithm
