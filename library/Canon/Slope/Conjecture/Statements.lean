/-
The slope conjecture and the strong slope conjecture.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Slope.JonesSlope
import Canon.Slope.QuasiPolynomial
import Canon.Slope.BoundarySlope
import Canon.Manifold3.EssentialSurface
import Canon.Diagram.Presents
import Canon.Knot.Ambient
import Canon.Knot.Montesinos
import Canon.Knot.Tame
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Surface.BoundaryComponents
import Canon.Manifold.Orientation.Sphere

/-!
# The slope conjectures

The slope conjecture of Garoufalidis relates the degrees of the coloured Jones polynomials of a
knot in the 3-sphere to the boundary slopes of its essential surfaces: every Jones slope is a
boundary slope.  The strong slope conjecture of Kalfagianni and Tran adds that the linear term of
the degree is the Euler characteristic of such a surface, divided by the number of its boundary
circles and by the denominator of the slope.

The coloured Jones polynomials of a knot `K` are computed from a diagram `(D, o)` of `K`: each
statement says that `K` has a diagram and makes its claim for every diagram of `K`.  In the slope
conjecture the knot is a tame knot `C`, a subset of the sphere, and the diagrams are those of the
smooth knots ambient isotopic to `C`.  It is stated in two parts: the inclusion for the Jones
slopes taken from the highest degrees, and the equivalence, for all knots together, of this
inclusion with the inclusion for the Jones slopes taken from the lowest degrees, which is how the
mirror image relates the two.  The 3-sphere carries its standard orientation, which fixes the
signs of the slopes.
-/

open scoped Manifold
open Filter

namespace Slope

/-- The slope conjecture.  For every tame knot `C` in the 3-sphere: `C` is ambient isotopic to a
smooth knot that has a diagram, and for every smooth knot `K` ambient isotopic to `C` and every
diagram `(D, o)` of `K`, every element of the set `js_K` of Jones slopes of `K`, taken from the
highest degrees, is a boundary slope of `K`.  Moreover, this inclusion holds for every tame knot
if and only if, for every tame knot, every element of the set `js*_K`, taken from the lowest
degrees, is a boundary slope of `K`: together the two parts say that `js_K ∪ js*_K` consists of
boundary slopes.

Catalogue: qt-thm-slope-conjecture
First proved or stated (we believe): Garoufalidis (2009), The Jones slopes of a knot.
See more: futer-kalfagianni-purcell-slopes p.1
Convention: the second part gives the form of the cited page, `js_K ∪ js*_K ⊂ bs_K`; it is equivalent to Garoufalidis's `2 js_K ⊂ bs_K` for all knots, as `js*_K = -js_{K*}` and `bs_{K*} = -bs_K` for the mirror image `K*`; his `2 js_K` is `js_K` here (factor 4); a tame knot is read on smooth knots isotopic to it -/
theorem slope_conjecture :
    (∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      (∃ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
          (D : Diagram.PD) (o : D.Orientation),
          Knot.AmbientIsotopic K.carrier C ∧ D.IsDiagramOfSphere o K) ∧
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : Diagram.PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    ((∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : Diagram.PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ jonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ↔
      ∀ C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Knot.IsTame C →
      ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (D : Diagram.PD) (o : D.Orientation),
        Knot.AmbientIsotopic K.carrier C → D.IsDiagramOfSphere o K →
        ∀ x ∈ lowerJonesSlopes D o, ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
          Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) := sorry

/-- The strong slope conjecture.  Let `K` be a knot in the 3-sphere.  Then `K` has a diagram,
and for every diagram `(D, o)` of `K`: for large `n` the highest power of `q` in the coloured
Jones polynomial of colour `n`, which has the value `[n]` on the unknot, is
`a(n) * n ^ 2 + b(n) * n + c(n)` for a quadratic quasi-polynomial.  Write a Jones slope
`4 * a(n)` as `p / s` with `p`, `s` coprime and `s > 0`.  Then the exterior of `K` contains an
essential surface `S` of boundary slope `p / s`, no component of which is a 2-sphere, such that
`χ(S) / (|∂S| * s) = 2 * b(m)` for some `m`.

Catalogue: qt-thm-strong-slope-conjecture
Convention: the coefficients `a` and `b` are periodic, so their values at large arguments are all their values, and `n` and `m` range over all natural numbers
First proved or stated (we believe): Kalfagianni, Tran (2015), Knot cabling and the degree of the colored Jones polynomial. -/
theorem strong_slope_conjecture
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    ∃ P : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
    ∀ (n : ℕ) (p s : ℤ), IsCoprime p s → 0 < s → 4 * P.a n = p / s →
    ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
      Manifold3.IsEssentialSurface S ∧
      T.HasBoundarySlope (Manifold.sphereOrientation 3) S p s ∧
      (∀ x : ↥S, IsEmpty
        (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
      ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
        ((Surface.numBoundaryComponents ↥S : ℚ) * s) =
          2 * P.b m := sorry

/-- The slope conjectures for Montesinos knots with three rational tangles.  Let `K` be the
Montesinos knot `M(e; r₁, r₂, r₃)`.  Then `K` has a diagram, and for every diagram `(D, o)` of `K`:
for large `n` the highest and the lowest power of `q` in its coloured Jones polynomial of colour
`n`, which has the value `[n]` on the unknot, are `a(n) * n ^ 2 + b(n) * n + c(n)` and
`a*(n) * n ^ 2 + b*(n) * n + c*(n)` for two quadratic quasi-polynomials, and:

* every number `4 * a(n)` and every number `4 * a*(n)` is a boundary slope of `K`;
* if `4 * a(n) = a / b` with `a`, `b` coprime and `b > 0`, the exterior of `K` contains an
  essential surface `S` of boundary slope `a / b`, no component of which is a 2-sphere, with
  `χ(S) / (|∂S| * b) = 2 * b(m)` for some `m`;
* if `4 * a*(n) = a / b` with `a`, `b` coprime and `b > 0`, the exterior of `K` contains an
  essential surface `S` of boundary slope `a / b`, no component of which is a 2-sphere, with
  `-χ(S) / (|∂S| * b) = 2 * b*(m)` for some `m`.

Catalogue: qt-thm-newst-130
Convention: the coefficients are periodic, so their values at large arguments are all their values, and `n` and `m` range over all natural numbers; the surfaces have no 2-sphere components, as the strong slope conjecture requires
First proved or stated (we believe): Garoufalidis (2011), The Jones slopes of a knot (slope conjecture); Kalfagianni, Tran (2015), Knot cabling and the degree of the colored Jones polynomial (strong version). -/
theorem slope_conjectures_montesinos
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (e : ℤ) (r₁ r₂ r₃ : ℚ) (hK : Knot.IsMontesinos K e [r₁, r₂, r₃]) :
    (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K) ∧
    ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
    ∃ P Q : QuadraticQuasiPolynomial,
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
    (∀ᶠ n : ℕ in atTop,
      LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
    (∀ n : ℕ,
      (∃ a b : ℤ, b ≠ 0 ∧ 4 * P.a n = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
      ∃ a b : ℤ, b ≠ 0 ∧ 4 * Q.a n = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b) ∧
    (∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * P.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, (AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * P.b m) ∧
    ∀ (n : ℕ) (a b : ℤ), IsCoprime a b → 0 < b → 4 * Q.a n = a / b →
      ∃ (T : Knot.Tube K) (S : Set ↥T.exterior),
        Manifold3.IsEssentialSurface S ∧
        T.HasBoundarySlope (Manifold.sphereOrientation 3) S a b ∧
        (∀ x : ↥S, IsEmpty
          (↥(connectedComponent x) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
        ∃ m : ℕ, -(AlgebraicTopology.eulerCharacteristic ↥S : ℚ) /
          ((Surface.numBoundaryComponents ↥S : ℚ) * b) =
            2 * Q.b m := sorry

end Slope
