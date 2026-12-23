/-
The disc with four marked points on its boundary: the crossing and its two smoothings.
-/
import Canon.Published2.MarkedSurface.Crossingless
import Canon.Skein.MulticurveLink
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The crossing in a disc with four marked points

A skein relation compares pictures in a small disc which the strands enter and leave at four points
of the boundary.  With these points as marked points the disc is a marked surface, and the pictures
are links in it: the crossing of two diameters, and the two ways to join the four points by arcs
which do not cross.

## Main definitions

* `Published2.FourPointDisc M`: coordinates which make a surface with the marked points `M` the unit
  disc with the marked points `1`, `i`, `-1`, `-i`.
* `Published2.FourPointDisc.IsCrossing D top L`: the link `L` is the crossing of the two diameters,
  and `top` says which of them is above.
* `Published2.FourPointDisc.IsSmoothing D ε X`: the multicurve `X` is the smoothing of the crossing
  with the sign `ε`.
* `Published2.FourPointDisc.kauffmanRelations D`: the Kauffman skein relations `L = q X + q⁻¹ Y`
  between a crossing `L` and its two smoothings `X` and `Y`.
-/

open Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2

variable {S : Type*} [TopologicalSpace S]

/-- A **disc with four marked points** on its boundary: coordinates which identify the surface `S`
with the closed unit disc of the complex plane, such that the marked points, those of the set `M`,
are the four points with the coordinates `1`, `i`, `-1` and `-i`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.5
Convention: the source's 4-gon, a disc with four marked points on the boundary, here together with coordinates that name these points in their cyclic order. -/
structure FourPointDisc (M : Set S) where
  /-- The coordinates. -/
  coord : S ≃ₜ Metric.closedBall (0 : ℂ) 1
  /-- The marked points have the coordinates `1`, `i`, `-1` and `-i`. -/
  mem_marked : ∀ p, p ∈ M ↔ (coord p : ℂ) ∈ ({1, Complex.I, -1, -Complex.I} : Set ℂ)

namespace FourPointDisc

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold I ∞ S]
  {M : Set S}

open Classical in
/-- The link `L` in the disc with four marked points is the **crossing**: it consists of two curves,
the diameter on the real axis and the diameter on the imaginary axis.  At the centre of the disc,
where they cross, the diameter on the real axis is above if `top` is true, and the one on the
imaginary axis if it is false.

See more: muller-skein-cluster-marked-surfaces p.10
Convention: the picture on the left of the Kauffman skein relation, in coordinates of the disc; a curve is given by any parametrisation, and a curve on a diameter runs through all of it, as it ends at marked points. -/
def IsCrossing (D : FourPointDisc M) (top : Bool) (L : MulticurveLink I M) : Prop :=
  ∃ x y : L.curves, (∀ c, c = x ∨ c = y) ∧ (∀ t, (D.coord (x.1.toFun t) : ℂ).im = 0) ∧
    (∀ t, (D.coord (y.1.toFun t) : ℂ).re = 0) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, x.1.toFun t = y.1.toFun u →
      (L.Over (x, t) (y, u) ↔ top = true)

/-- The multicurve `X` in the disc with four marked points is the **smoothing** of the crossing with
the sign `ε`: it consists of two arcs without crossings, one of which joins the marked points `1`
and `ε i` and the other one `-1` and `-ε i`.

See more: muller-skein-cluster-marked-surfaces p.10
Convention: the pictures on the right of the Kauffman skein relation, up to isotopy of the disc; if the coordinates are positively oriented and the diameter on the real axis is above, the picture with the coefficient `q` is the one with `ε = -1`. -/
def IsSmoothing (D : FourPointDisc M) (ε : ℤˣ) (X : Multiset (MarkedCurve I S M)) : Prop :=
  MarkedSurface.IsCrossingless X ∧ ∃ x y : MarkedCurve I S M, X = {x, y} ∧
    ({(D.coord (x.toFun 0) : ℂ), (D.coord (x.toFun 1) : ℂ)} : Set ℂ) = {1, ε * Complex.I} ∧
    ({(D.coord (y.toFun 0) : ℂ), (D.coord (y.toFun 1) : ℂ)} : Set ℂ) = {-1, -ε * Complex.I}

/-- The **Kauffman skein relations** `L = q X + q⁻¹ Y` in a disc with four marked points, as the
elements `L - (q X + q⁻¹ Y)` of the free module on the links over the ring of Laurent polynomials in
`q^(1/2)`: `L` is a crossing of the two diameters, and `X` and `Y` are its two smoothings.  When the
upper diameter is turned counterclockwise until it lies on the lower one, it sweeps two of the four
quarters of the disc; `X` joins these two quarters and `Y` the other two.

See more: muller-skein-cluster-marked-surfaces p.10
Convention: the disc has the orientation of its coordinates; the diameter on the real axis is above for `ε = 1` and the one on the imaginary axis for `ε = -1`; the surface is this disc; the links are not yet identified up to homotopy; `T n` is the power `q^(n/2)`. -/
def kauffmanRelations (D : FourPointDisc M) : Set (MulticurveLink I M →₀ LaurentPolynomial ℤ) :=
  {x | ∃ (ε : ℤˣ) (L X Y : MulticurveLink I M), D.IsCrossing (ε = 1) L ∧
    D.IsSmoothing (-ε) X.curves ∧ D.IsSmoothing ε Y.curves ∧
    x = .single L 1 - (.single X (.T 2) + .single Y (.T (-2)))}

end FourPointDisc

end Published2
