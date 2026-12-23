/-
Polynomial identities of rings: noncommutative polynomials over the integers and their values.
-/
import Canon.RingTheory.Center.Extension
import Mathlib.Algebra.FreeAlgebra
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.TwoSidedIdeal.Basic

/-!
# Polynomial identities

The free algebra `FreeAlgebra ℤ X` is the ring `ℤ⟨X⟩` of polynomials with integer coefficients in
noncommuting variables indexed by `X`.  Through `FreeAlgebra.equivMonoidAlgebraFreeMonoid` such a
polynomial is a finitely supported function on the words `FreeMonoid X`; the words on which it
does not vanish are its monomials, the length of a word is its total degree, and the number of
times a letter `i` occurs in it is its degree in the variable `i`.

## Main definitions

* `FreeAlgebra.evalSet R f`: the set `f(R)` of all values of `f` on a ring `R`.
* `FreeAlgebra.IsPolynomialIdentity R f`: `f` vanishes identically on `R`, that is `f(R) = {0}`.
* `FreeAlgebra.IsLinearIn f i`: every monomial of `f` has degree one in the variable `i`.
* `FreeAlgebra.IsMultilinear f`: `f` is linear in every variable.
* `FreeAlgebra.Monic f`: some monomial of `f` of greatest total degree has coefficient `1` or `-1`.
* `IsPIRing R`: `R` has a monic polynomial identity.
* `FreeAlgebra.razmyslov n`: the Razmyslov polynomial in `2 n ^ 2 + 2` variables.
-/

universe u v

namespace FreeAlgebra

variable {X : Type u}

/-- The set `f(R)` of values of a noncommutative polynomial `f ∈ ℤ⟨X⟩` on a ring `R`: all elements
`f(r)` of `R`, where `r : X → R` runs over the assignments of elements of `R` to the variables and
`f(r) = FreeAlgebra.lift ℤ r f` is the result of substituting `r x` for each variable `x`.  The
variables may be indexed by any type `X`; for `X = Fin n` these are the values at `n`-tuples.

See more: fkl-unicity p.7 -/
def evalSet (R : Type v) [Ring R] (f : FreeAlgebra ℤ X) : Set R :=
  Set.range fun r : X → R => lift ℤ r f

/-- A noncommutative polynomial `f ∈ ℤ⟨X⟩` is a polynomial identity of the ring `R` when its set
of values on `R` (`FreeAlgebra.evalSet`) is `{0}`: every substitution of elements of `R` for the
variables makes `f` vanish.

See more: fkl-unicity p.7 -/
def IsPolynomialIdentity (R : Type v) [Ring R] (f : FreeAlgebra ℤ X) : Prop :=
  evalSet R f = {0}

/-- A noncommutative polynomial `f ∈ ℤ⟨X⟩` is linear in the variable `i` when in every monomial of
`f` (every word with a non-zero coefficient) the letter `i` occurs exactly once.  The zero
polynomial has no monomials, so it is linear in every variable.

See more: fkl-unicity p.7 -/
def IsLinearIn [DecidableEq X] (f : FreeAlgebra ℤ X) (i : X) : Prop :=
  ∀ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, w.toList.count i = 1

/-- A noncommutative polynomial `f ∈ ℤ⟨X⟩` is multilinear when it is linear in each variable
`i : X` (`FreeAlgebra.IsLinearIn`): every letter occurs exactly once in every monomial of `f`.

See more: fkl-unicity p.7 -/
def IsMultilinear [DecidableEq X] (f : FreeAlgebra ℤ X) : Prop :=
  ∀ i : X, IsLinearIn f i

/-- A noncommutative polynomial `f ∈ ℤ⟨X⟩` is monic when some word `w` whose coefficient in `f`
is a unit of `ℤ`, that is `1` or `-1`, is at least as long as every monomial of `f`: one of the
monomials of greatest total degree has coefficient `±1`.  The zero polynomial is not monic.

See more: fkl-unicity p.7 -/
def Monic (f : FreeAlgebra ℤ X) : Prop :=
  ∃ w : FreeMonoid X, IsUnit ((equivMonoidAlgebraFreeMonoid f).coeff w) ∧
    ∀ v ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, v.length ≤ w.length

/-- A noncommutative polynomial `f` is a central polynomial of the ring `R` when it is homogeneous
of some positive degree, all its values on `R` lie in the centre of `R`, and it is not a
polynomial identity of `R`. -/
def IsCentralPolynomial (R : Type v) [Ring R] (f : FreeAlgebra ℤ X) : Prop :=
  (∃ d : ℕ, 0 < d ∧ ∀ w ∈ (equivMonoidAlgebraFreeMonoid f).coeff.support, w.length = d) ∧
    evalSet R f ⊆ (Subring.center R : Set R) ∧ ¬ IsPolynomialIdentity R f

/-- The word of the Razmyslov polynomial for a permutation `σ` and a position `k`: the cyclic
rotation of `x_{σ 0} y_0 ⋯ x_{σ (n² - 1)} y_{n² - 1} z` that begins at `x_{σ k}`, with the letter
`w` inserted after its first letter.  The letters `x_i`, `y_i`, `z`, `w` are `Sum.inl i`,
`Sum.inr (Sum.inl i)`, `Sum.inr (Sum.inr 0)` and `Sum.inr (Sum.inr 1)`. -/
def razmyslovWord (n : ℕ) (σ : Equiv.Perm (Fin (n ^ 2))) (k : Fin (n ^ 2)) :
    List (Fin (n ^ 2) ⊕ Fin (n ^ 2) ⊕ Fin 2) :=
  ((((List.finRange (n ^ 2)).flatMap fun i => [Sum.inl (σ i), Sum.inr (Sum.inl i)]) ++
    [Sum.inr (Sum.inr (0 : Fin 2))]).rotate (2 * k)).insertIdx 1
      (Sum.inr (Sum.inr (1 : Fin 2)))

/-- The `n`-th Razmyslov polynomial, in the `2 n ^ 2 + 2` variables `x_i`, `y_i` (`i < n ^ 2`), `z`
and `w`: the sum over all permutations `σ` and positions `k` of `sign σ` times the word
`FreeAlgebra.razmyslovWord n σ k`. -/
noncomputable def razmyslov (n : ℕ) : FreeAlgebra ℤ (Fin (n ^ 2) ⊕ Fin (n ^ 2) ⊕ Fin 2) :=
  ∑ σ : Equiv.Perm (Fin (n ^ 2)), ∑ k : Fin (n ^ 2),
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ((razmyslovWord n σ k).map (ι ℤ)).prod

end FreeAlgebra

/-- A ring is a PI ring when some monic polynomial in finitely many noncommuting variables is a
polynomial identity of it. -/
def IsPIRing (R : Type v) [Ring R] : Prop :=
  ∃ (n : ℕ) (f : FreeAlgebra ℤ (Fin n)), FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity R f

/-- A ring is prime when it is non-trivial and `a R b = 0` only if `a = 0` or `b = 0`. -/
def IsPrimeRing (R : Type v) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0

namespace TwoSidedIdeal

/-- A two-sided ideal is prime when the quotient ring by it is a prime ring. -/
def IsPrime {R : Type v} [Ring R] (I : TwoSidedIdeal R) : Prop :=
  IsPrimeRing I.ringCon.Quotient

end TwoSidedIdeal

namespace Ring

/-- The PI degree of a ring, read off from the least number of variables of a monic multilinear
polynomial identity: half of that number (`0` if there is no such identity). -/
noncomputable def piDegree (R : Type v) [Ring R] : ℕ :=
  sInf {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
    FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity R f} / 2

end Ring
