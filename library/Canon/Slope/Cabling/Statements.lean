/-
The slope conjecture for connected sums, and the slope conjectures for iterated torus knots.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.Slope.JonesSlope
import Canon.Slope.JonesLinearTerm
import Canon.Topology.ThreeManifold.EssentialSurface.SlopeRatio
import Canon.Slope.BoundarySlope
import Canon.Slope.SlopeConjecture
import Canon.Slope.StrongSlopeConjecture
import Canon.Slope.QuasiPolynomial
import Canon.Knot.SphereMirror
import Canon.LinkPoly.QDegree
import Canon.Diagram.Presents
import Canon.Diagram.Adequate
import Canon.Knot.Cable
import Canon.Knot.SphereConnectedSum
import Canon.Manifold.Orientation.Sphere

/-!
# The slope conjectures for connected sums and iterated torus knots

The slope conjecture passes to connected sums (Motegi–Takata); the slope conjecture and the
strong slope conjecture hold for iterated torus knots and for iterated cables of adequate knots
(Kalfagianni–Tran).  The theorem on the cables of a knot is in
`Canon/Slope/Cable/Statements.lean`.

The coloured Jones polynomials of a knot are those of a diagram of it; the 3-sphere carries its
standard orientation, which fixes the signs of the slopes.
-/

open scoped Manifold
open Filter

namespace Slope

/-- The slope conjecture and connected sums.  Let the knot `K` in the 3-sphere be a connected sum
of the knots `K₁` and `K₂`, with diagrams `(D, o)`, `(D₁, o₁)` and `(D₂, o₂)`.  For each knot
take its Jones slopes, the elements of the sets `js` and `js*` of cluster points of the sequences
`4 * δ(n) / n ^ 2` and `4 * δ*(n) / n ^ 2`, where `δ(n)` and `δ*(n)` are the highest and the
lowest power of `q` in its reduced coloured Jones polynomial of colour `n`.  If all Jones slopes
of `K₁` are boundary slopes of `K₁` and all Jones slopes of `K₂` are boundary slopes of `K₂`,
then all Jones slopes of `K` are boundary slopes of `K`.

Catalogue: qt-thm-slope-conjecture-is-closed-under-connected-sum
Convention: boundary slopes are those of the essential surfaces of Kalfagianni and Tran, which may be one-sided or disconnected; a component of such a surface, or of its orientable double, is a connected orientable essential surface of the same slope
First proved or stated (we believe): Motegi, Takata (2015), The slope conjecture for graph knots. -/
theorem slope_conjecture_connectedSum
    (K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K)
    (D₁ : Diagram.PD) (o₁ : D₁.Orientation) (hD₁ : D₁.IsDiagramOfSphere o₁ K₁)
    (D₂ : Diagram.PD) (o₂ : D₂.Orientation) (hD₂ : D₂.IsDiagramOfSphere o₂ K₂)
    (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o K)
    (h₁ : ∀ x ∈ jonesSlopes D₁ o₁ ∪ lowerJonesSlopes D₁ o₁,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K₁ a b)
    (h₂ : ∀ x ∈ jonesSlopes D₂ o₂ ∪ lowerJonesSlopes D₂ o₂,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K₂ a b) :
    ∀ x ∈ jonesSlopes D o ∪ lowerJonesSlopes D o,
      ∃ a b : ℤ, b ≠ 0 ∧ x = a / b ∧
        Knot.IsBoundarySlope (Manifold.sphereOrientation 3) K a b := sorry

/-- The slope conjectures for iterated torus knots, and for iterated cables of adequate knots.
Let the knot `K` in the 3-sphere be an iterated torus knot, or an iterated cable of a knot with an
adequate diagram.  Then `K` satisfies the slope conjecture, for both degrees, and `K` and its
mirror image satisfy the strong slope conjecture, branch by branch.  For every diagram `(D, o)`
of `K` the lowest power of `q` in the coloured Jones polynomial of colour `n`, which has the value
`[n]` on the unknot, is for large `n` a quadratic quasi-polynomial `a*(n) * n ^ 2 + b*(n) * n +
c*(n)`, and the lower Jones slopes are the numbers `4 * a*(n)`.  Let further `L` be `K` or the
mirror image of `K`.  Then `L` has a diagram and satisfies the strong slope conjecture, with the
linear Jones term of the same branch as the Jones slope: for every diagram `(D, o)` of `L` the
highest power of `q` is `a(n) * n ^ 2 + b(n) * n + c(n)` for large `n`, for a quadratic
quasi-polynomial, the set `js` of Jones slopes consists of the numbers `4 * a(n)`, the set `jx`
of linear Jones terms of the numbers `2 * b(n)`, and for every `n` the exterior of `L`, cut out by
a zero-framed tube that preserves orientation, contains an essential surface `S` without 2-sphere
components, of boundary slope `4 * a(n) = α / β` in lowest terms with `β > 0`, with
`χ(S) / (|∂S| * β) = 2 * b(n)`.

Catalogue: qt-thm-slope-conjecture-for-torus-knots
First proved or stated (we believe): Kalfagianni, Tran (2015), Knot cabling and the degree of the colored Jones polynomial; Baker, Motegi, Takata (2018), The strong slope conjecture for cablings and connected sums [degree formula for repeated cabling].
See more: kalfagianni-tran-knot-cabling p.4
Convention: iterated cables of adequate knots are included (Corollary 1.7, Theorem 1.4); `x` is the linear term of the branch of the slope, one element of `jx`, so this refines the strong slope conjecture; the mirror image gives the lowest degree; surfaces have no 2-sphere components -/
theorem slope_conjectures_iteratedTorusKnot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsIteratedTorusKnot K ∨
      ∃ (K₀ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (l : List (ℤ × ℤ)),
        (∃ (D₀ : Diagram.PD) (o₀ : D₀.Orientation),
          D₀.IsDiagramOfSphere o₀ K₀ ∧ D₀.IsAdequate) ∧ Knot.IsIteratedCable l K₀ K) :
    Knot.SatisfiesSlopeConjecture K ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K →
        ∃ Q : QuadraticQuasiPolynomial,
          (∀ᶠ n : ℕ in atTop,
            LinkPoly.minQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = Q.eval n) ∧
          lowerJonesSlopes D o = Set.range (fun n : ℕ => ((4 * Q.a n : ℚ) : ℝ))) ∧
      ∀ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        L = K ∨ L = K.sphereMirror →
        (∃ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L) ∧
        Knot.SatisfiesStrongSlopeConjecture L ∧
        ∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o L →
          ∃ P : QuadraticQuasiPolynomial,
            (∀ᶠ n : ℕ in atTop,
              LinkPoly.maxQDegree (LinkPoly.toRatFunc (LinkPoly.coloredJones D o n)) = P.eval n) ∧
            jonesSlopes D o = Set.range (fun n : ℕ => ((4 * P.a n : ℚ) : ℝ)) ∧
            jonesLinearTerms D o = Set.range (fun n : ℕ => ((2 * P.b n : ℚ) : ℝ)) ∧
            ∀ n : ℕ, ∃ (T : Knot.Tube L) (S : Set ↥T.exterior),
              T.IsZeroFramed ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
              IsEssentialSurfaceOfSlope T S (4 * P.a n).num (4 * P.a n).den ∧
              (∀ x : ↥S, IsEmpty
                (↥(connectedComponent x) ≃ₜ
                  ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) ∧
              eulerSlopeRatio ↥S (4 * P.a n).den = 2 * P.b n := sorry

end Slope
