/-
The strong slope conjecture for a knot, with slope and linear term from congruent colours.
-/
import Canon.Slope.StrongSlopeConjecture
import Mathlib.Data.Nat.ModEq

/-!
# The strong slope conjecture with congruent colours

For large `n` the highest power of `q` in the `n`-th coloured Jones polynomial of a knot is a
quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`.  Kalfagianni and Tran conjecture that every
Jones slope `4 a(n)` is the slope of an essential surface whose ratio is a number `2 b(m)`.  Here
one may ask in addition that the colours `m` and `n` be congruent modulo a number `N`.  For `N = 1`
this asks nothing more, and the condition is their conjecture.  For `N = 0` slope and ratio belong
to the same colour.  In this form the conjecture passes from a knot to its cables: the polynomials
of a `(p, q)`-cable with even `q` depend on the odd colours of the knot alone.

## Main definitions

* `StatementNotions.SlopesRealizedMod`: a sequence is eventually a quadratic quasi-polynomial, and
  each number `4 a(n)` is in a given relation to a number `2 b(m)` with `m ≡ n` modulo `N`.
* `StatementNotions.DegreesRealized`: the same for the highest powers of `q` in the coloured Jones
  polynomials of a diagram.
* `StatementNotions.SatisfiesStrongSlopeConjectureMod`: the strong slope conjecture for a knot, with
  slope and linear term from colours that are congruent modulo `N`.
-/

open scoped Manifold

namespace StatementNotions

/-- For large `n` the sequence `δ` is `a(n) n² + b(n) n + c(n)` for a quadratic quasi-polynomial,
and each number `4 a(n)` is in the relation `R` to one of the numbers `2 b(m)` with `m` congruent to
`n` modulo `N`. -/
def SlopesRealizedMod (N : ℕ) (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  ∃ P : QuadraticQuasiPolynomial, (∀ᶠ n : ℕ in Filter.atTop, δ n = P.eval n) ∧
    ∀ n : ℕ, ∃ m : ℕ, m ≡ n [MOD N] ∧ R (4 * P.a n) (2 * P.b m)

/-- The highest powers of `q` in the coloured Jones polynomials of a diagram are `a(n) n² + b(n) n +
c(n)` for large `n`, and each number `4 a(n)` is in the relation `R` to one of the numbers `2 b(m)`
with `m` congruent to `n` modulo `N`. -/
def DegreesRealized (N : ℕ) (R : ℚ → ℚ → Prop) (D : Diagram.PD) (o : D.Orientation) : Prop :=
  SlopesRealizedMod N R fun n =>
    LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n))

/-- The knot `K` of the 3-sphere satisfies the strong slope conjecture with slope and linear term
from colours that are congruent modulo `N`.

For an oriented diagram of `K` let `δ(n)` be the highest power of `q` in the `n`-th coloured Jones
polynomial, with the value `[n]` on the unknot.  The condition is that `δ(n)` is, for large `n`,
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial, and that for each Jones slope
`4 * a(n) = α / β`, in lowest terms with `β > 0`, the exterior of `K` contains an essential surface
`S` of boundary slope `α / β` without 2-sphere components such that `χ(S) / (|∂S| * β)` is one of
the numbers `2 * b(m)` with `m` congruent to `n` modulo `N`.

For `N = 1` every `m` is admitted, and this is the strong slope conjecture,
`Knot.SatisfiesStrongSlopeConjecture`.  For `N = 0` only `m = n` is admitted: for every `n` there is
a surface of slope `4 * a(n)` and ratio `2 * b(n)`.

See more: kalfagianni-tran-knot-cabling p.3; kalfagianni-tran-knot-cabling p.23
Convention: Conjecture 1.6, with slope and ratio from any two colours, is the case `N = 1`; the other cases imply it and ask for more, `N = 0`, as in the theorem on cables, that slope and ratio belong to the same colour; they are the same if the period is prime to `N`; the similar statement on the lowest degrees is the condition on the mirror image. -/
def SatisfiesStrongSlopeConjectureMod (N : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    DegreesRealized N (Knot.HasJonesSurface K) D o

end StatementNotions
