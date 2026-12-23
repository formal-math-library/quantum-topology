/-
The strong slope conjecture for a knot.
-/
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.QDegree
import Canon.Slope.QuasiPolynomial
import Canon.Diagram.Presents
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# The strong slope conjecture for a knot

For large `n` the highest power of `q` in the `n`-th coloured Jones polynomial of a knot is a
quadratic quasi-polynomial `a(n) n² + b(n) n + c(n)`, with periodic coefficients.  The strong slope
conjecture of Kalfagianni and Tran asks that every Jones slope `4 a(n) = α / β` be the slope of an
essential surface whose Euler characteristic, divided by `|∂S| β`, is one of the numbers `2 b(m)`.

## Main definitions

* `Knot.SatisfiesStrongSlopeConjecture`: the knot satisfies the strong slope conjecture.
-/

open scoped Manifold

namespace Slope

/-- For large `n` the sequence `δ` is `a(n) n² + b(n) n + c(n)` for a quadratic quasi-polynomial,
and each number `4 a(n)` is in the relation `R` to one of the numbers `2 b(m)`. -/
def SlopesRealized (R : ℚ → ℚ → Prop) (δ : ℕ → ℚ) : Prop :=
  ∃ P : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in Filter.atTop, δ n = P.eval n) ∧ ∀ n : ℕ, ∃ m : ℕ, R (4 * P.a n) (2 * P.b m)

end Slope

namespace Knot

/-- The exterior of the knot `K` of the 3-sphere, cut out by a zero-framed tube that preserves
orientation (so that its meridian and parallel are the standard meridian and longitude), contains
an essential surface `S` of slope `s`, no component of which is a 2-sphere, with
`χ(S) / (|∂S| * β) = x`.  Here the rational number `s`
is written `α / β` in lowest terms with `β > 0`, `χ(S)` is the Euler characteristic of `S` and
`|∂S|` the number of its boundary circles. -/
def HasJonesSurface (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (s x : ℚ) : Prop :=
  ∃ (T : Tube K) (S : Set ↥T.exterior),
    T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      IsEssentialSurfaceOfSlope T S s.num s.den ∧
    (∀ y : ↥S, IsEmpty
      (↥(connectedComponent y) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
    eulerSlopeRatio ↥S s.den = x

/-- The knot `K` of the 3-sphere satisfies the strong slope conjecture.

For an oriented diagram of `K` let `δ(n)` be the highest power of `q` in the `n`-th coloured Jones
polynomial, with the value `[n]` on the unknot.  The condition is that `δ(n)` is, for large `n`,
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial, and that for each Jones slope
`4 * a(n) = α / β`, in lowest terms with `β > 0`, the exterior of `K` contains an essential surface
`S` of boundary slope `α / β` without 2-sphere components such that `χ(S) / (|∂S| * β)` is one of
the numbers `2 * b(m)`.  By periodicity these numbers are the elements of the set `jx_K` of
cluster points of `2 * b(m)`, and the numbers `4 * a(n)` are the elements of `js_K`.

See more: kalfagianni-tran-knot-cabling p.3
Convention: `M_K` is the exterior of a zero-framed, orientation-preserving tube, which gives the standard meridian and longitude; `js_K`, `jx_K` are the values of the periodic `4a`, `2b`; the polynomial is any diagram's of `K`; no component of `S` is a 2-sphere, as spheres would shift the ratio at will. -/
def SatisfiesStrongSlopeConjecture
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    Slope.SlopesRealized (HasJonesSurface K) fun n =>
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n))

end Knot
