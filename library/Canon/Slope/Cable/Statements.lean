/-
The slope conjectures for the cables of a knot.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Slope.JonesSlope
import Canon.Slope.SlopeConjecture
import Canon.Slope.StrongSlopeConjecture
import Canon.Slope.StrongSlopeConjectureMod
import Canon.Slope.QuasiPolynomial
import Canon.Diagram.Presents
import Canon.Knot.Cable
import Canon.Knot.SphereMirror

/-!
# The slope conjectures under cabling

The slope conjecture and the strong slope conjecture pass from a knot to its cables, under
hypotheses on the degrees of its coloured Jones polynomials (Kalfagianni–Tran).

The coloured Jones polynomials of a knot are those of a diagram of it.
-/

open scoped Manifold
open Filter StatementNotions

namespace Slope

/-- The slope conjectures for cables.  Let `C` be a `(p, q)`-cable of a knot `K` in the 3-sphere,
with `p`, `q` coprime and `|q| > 1`, and let `(D, o)` and `(E, u)` be diagrams of `K` and of `C`.
Write `d₊` and `d₋` for the highest and the lowest power of `q` in the coloured Jones
polynomials, which have the value `[n]` on the unknot.  Suppose that for large `n` the degrees
`d₊` and `d₋` of `K` are `a(n) * n ^ 2 + b(n) * n + c(n)` and
`a*(n) * n ^ 2 + b*(n) * n + c*(n)` for quadratic quasi-polynomials of period at most `2`.  Then
the set `js_K` of upper Jones slopes of `K` consists of the numbers `4 * a(n)`, and the set
`js*_K` of lower Jones slopes of the numbers `4 * a*(n)`.  Suppose moreover that `b(n) ≤ 0` and
`b*(n) ≥ 0` for large `n` and that `p / q` is none of the numbers `4 * a(n)`.  Then every element
of `js_C` is `p * q` or `q ^ 2` times an element of `js_K`.  If `p / q` is none of the numbers
`4 * a*(n)` either, so that it is no Jones slope of `K`, then:

* every element of `js*_C` is `p * q` or `q ^ 2` times an element of `js*_K`;
* if `K` satisfies the slope conjecture, then `C` satisfies the slope conjecture;
* if `K` satisfies the strong slope conjecture for both degrees, with slope and linear term from
  the same `n`, then so does `C`, which in particular satisfies
  `Knot.SatisfiesStrongSlopeConjecture`, and its degrees `d₊` and `d₋` are for large `n` quadratic
  quasi-polynomials of period at most `2`.

The condition for the lowest degree is the one for the highest degree of the mirror image.  It says
that for every `n` some essential surface in the exterior of `K` has boundary slope
`4 * a*(n) = α / β`, in lowest terms with `β > 0`, and `χ / (|∂S| * β) = -2 * b*(n)`.

Catalogue: qt-thm-slope-conjecture-under-cabling
Convention: `js`, `js*` use value `1` on the unknot, which gives the same sets as `[n]`; slopes of surfaces are by the standard meridian and longitude; the surfaces have no sphere component; cable periods are at most `2`; the highest degree of the mirror image is minus the lowest of the knot
First proved or stated (we believe): Kalfagianni, Tran (2015), Knot cabling and the degree of the colored Jones polynomial. -/
theorem slope_conjectures_cable
    (K C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p q : ℤ)
    (hpq : IsCoprime p q) (hq : 1 < |q|) (hC : Knot.IsCable p q K C)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K)
    (E : Diagram.PD) (u : E.Orientation) (hE : E.IsDiagramOfSphere u C)
    (P Q : QuadraticQuasiPolynomial)
    (hP : ∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n)
    (hQ : ∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n)
    (hP2 : P.period ≤ 2) (hQ2 : Q.period ≤ 2) :
    jonesSlopes D o = Set.range (fun n : ℕ => ((4 * P.a n : ℚ) : ℝ)) ∧
    lowerJonesSlopes D o = Set.range (fun n : ℕ => ((4 * Q.a n : ℚ) : ℝ)) ∧
    ((∀ᶠ n : ℕ in atTop, P.b n ≤ 0) → (∀ᶠ n : ℕ in atTop, 0 ≤ Q.b n) →
      (∀ n : ℕ, (p : ℚ) / q ≠ 4 * P.a n) →
      (jonesSlopes E u ⊆
        (fun s : ℝ => (q : ℝ) ^ 2 * s) '' jonesSlopes D o ∪ {(p : ℝ) * q}) ∧
      ((∀ n : ℕ, (p : ℚ) / q ≠ 4 * Q.a n) →
        (lowerJonesSlopes E u ⊆
          (fun s : ℝ => (q : ℝ) ^ 2 * s) '' lowerJonesSlopes D o ∪ {(p : ℝ) * q}) ∧
        (Knot.SatisfiesSlopeConjecture K → Knot.SatisfiesSlopeConjecture C) ∧
        (SatisfiesStrongSlopeConjectureMod 0 K →
          SatisfiesStrongSlopeConjectureMod 0 K.sphereMirror →
          Knot.SatisfiesStrongSlopeConjecture C ∧
          SatisfiesStrongSlopeConjectureMod 0 C ∧
          SatisfiesStrongSlopeConjectureMod 0 C.sphereMirror ∧
          ∃ P' Q' : QuadraticQuasiPolynomial, P'.period ≤ 2 ∧ Q'.period ≤ 2 ∧
            (∀ᶠ n : ℕ in atTop,
              LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) = P'.eval n) ∧
            ∀ᶠ n : ℕ in atTop,
              LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones E u n)) =
                Q'.eval n))) := sorry

end Slope
