import Canon.Homfly.SymmetricColoured
import Canon.QHolonomic.RecursionPolynomial
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The minimal recurrence of the symmetrically coloured HOMFLY-PT invariants of a knot

The HOMFLY-PT invariants of a knot coloured by the symmetric powers form a sequence in `ℚ(a, q)`.
It has recurrences whose coefficients are polynomials in `a`, `q` and `q ^ n`. The simplest one is a
polynomial in four variables that the knot determines up to its sign.

## Main definitions

* `Published2.SymmetricHomfly.IsRecurrence f P`: the polynomial `P` is a recurrence of the sequence
  `f`.
* `Published2.SymmetricHomfly.IsMinimalRecurrence f P`: it is the minimal one.
* `Published2.SymmetricHomfly.IsKnotRecurrence K P`: it is the minimal recurrence of the invariants
  of the knot `K`.
-/

noncomputable section

namespace Published2.SymmetricHomfly

open Homfly Polynomial
open scoped Manifold

/-- The operator on sequences that belongs to a polynomial `P(L, M, x, q)` with integer
coefficients, for two elements `a` and `q` of a commutative ring. The outer variable, the shift, is
put for `L`, the inner variable, the multiplication by `q ^ n`, for `M`, and `a` for `x`. -/
def recurrenceOperator {R : Type*} [CommRing R] (a q : R) (P : MvPolynomial (Fin 4) ℤ) : R[X][X] :=
  MvPolynomial.eval₂ (Int.castRingHom R[X][X]) ![X, C X, C (C a), C (C q)] P

/-- The polynomial `P(L, M, x, q)` with integer coefficients is a **recurrence** of the sequence `f`
in `ℚ(a, q)`: the operator `P` kills `f`. Here `L` is the shift, which turns `f n` into `f (n + 1)`,
`M` is the multiplication of `f n` by `q ^ n`, `x` is `a`, and in every term the powers of `M` stand
on the left of those of `L`.

See more: gll-colored-homflypt-function p.6 ; aganagic-vafa-large-n-duality p.14
Convention: the variables `L`, `M`, `x`, `q` have the numbers from `0` to `3`; Aganagic and Vafa write `q` and `Q` for `q²` and `a²`; the zero polynomial is a recurrence of every sequence. -/
def IsRecurrence (f : ℕ → AQField) (P : MvPolynomial (Fin 4) ℤ) : Prop :=
  QHolonomic.IsRecursion (AQField.q : AQField) f
    (recurrenceOperator (AQField.a : AQField) AQField.q P)

/-- The polynomial `P(L, M, x, q)` is the **minimal recurrence** of the sequence `f` in `ℚ(a, q)`.
It is determined up to its sign.

See more: gll-colored-homflypt-function p.6 -/
structure IsMinimalRecurrence (f : ℕ → AQField) (P : MvPolynomial (Fin 4) ℤ) : Prop where
  /-- The polynomial is a recurrence of the sequence. -/
  isRecurrence : IsRecurrence f P
  /-- No recurrence has a smaller degree in `L`. -/
  degreeOf_le : ∀ P', P' ≠ 0 → IsRecurrence f P' → P.degreeOf 0 ≤ P'.degreeOf 0
  /-- No recurrence of the same degree in `L` has a smaller total degree. -/
  totalDegree_le : ∀ P', P' ≠ 0 → IsRecurrence f P' → P'.degreeOf 0 = P.degreeOf 0 →
    P.totalDegree ≤ P'.totalDegree
  /-- The coefficients have no common divisor; in particular they are not all zero. -/
  isUnit_of_dvd : ∀ d : ℤ, MvPolynomial.C d ∣ P → IsUnit d

/-- The polynomial `P(L, M, x, q)` is the **recurrence of the knot** `K`: the minimal recurrence of
its HOMFLY-PT invariants coloured by the symmetric powers, the knot having framing zero.

See more: gll-colored-homflypt-function p.6 -/
def IsKnotRecurrence (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (P : MvPolynomial (Fin 4) ℤ) : Prop :=
  ∃ f, IsSymmetricColouredHomfly K f ∧ IsMinimalRecurrence f P

end Published2.SymmetricHomfly
