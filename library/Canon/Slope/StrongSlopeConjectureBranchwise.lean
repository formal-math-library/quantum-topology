/-
The strong slope conjecture for a knot, on every branch of the degree.
-/
import Canon.Slope.StrongSlopeConjecture

/-!
# The strong slope conjecture on every branch

For large `n` the highest power of `q` in the `n`-th coloured Jones polynomial of a knot is a
quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`.  Its branches are the quadratic polynomials
that it agrees with on the residue classes of `n` modulo the period.  The strong slope conjecture
asks for an essential surface of every slope `4 a(n)`; on every branch it also asks for the ratio
`2 b(n)` of the same branch.

## Main definitions

* `Slope.BranchesRealized`: a sequence is eventually a quadratic quasi-polynomial and the pair of
  numbers of each branch is in a given relation.
* `Slope.DegreeBranchesRealized`: the same for the highest powers of `q` in the coloured Jones
  polynomials of a diagram.
* `Knot.SatisfiesStrongSlopeConjectureBranchwise`: every branch of the degree of the coloured Jones
  polynomials of the knot is realised by an essential surface.
-/

open scoped Manifold

namespace Slope

/-- For large `n` the sequence `δ` is `a(n) n² + b(n) n + c(n)` for a quadratic quasi-polynomial,
and for every `n` the pair `(4 a(n), 2 b(n))` of that branch is in the relation `R`. -/
def BranchesRealized (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  ∃ P : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in Filter.atTop, δ n = P.eval n) ∧ ∀ n : ℕ, R (4 * P.a n) (2 * P.b n)

/-- The highest powers of `q` in the coloured Jones polynomials of a diagram are `a(n) n² + b(n) n +
c(n)` for large `n`, and for every `n` the pair `(4 a(n), 2 b(n))` is in the relation `R`. -/
def DegreeBranchesRealized (R : ℚ → ℚ → Prop) (D : Diagram.PD) (o : D.Orientation) : Prop :=
  BranchesRealized R fun n =>
    LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n))

end Slope

namespace Knot

/-- The knot `K` of the 3-sphere satisfies the strong slope conjecture on every branch.

For an oriented diagram of `K` let `δ(n)` be the highest power of `q` in the `n`-th coloured Jones
polynomial, with the value `[n]` on the unknot.  The condition is that `δ(n)` is, for large `n`,
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial, and that for every `n`, with
`4 * a(n) = α / β` in lowest terms and `β > 0`, the exterior of `K` contains an essential surface
`S` of boundary slope `α / β` without 2-sphere components such that `χ(S) / (|∂S| * β) = 2 * b(n)`.

See more: kalfagianni-tran-knot-cabling p.3
See more: kalfagianni-tran-knot-cabling p.16
Convention: slope and ratio belong to the same `n`, as in Theorem 3.9 (p.16), where there is one branch; Conjecture 1.6 (p.3) admits the ratio `2 * b(m)` of any `m` and follows; exterior, polynomials and surfaces are as in `Knot.SatisfiesStrongSlopeConjecture`. -/
def SatisfiesStrongSlopeConjectureBranchwise
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    Slope.DegreeBranchesRealized (HasJonesSurface K) D o

end Knot
