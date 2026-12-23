import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneCertificate
import Canon.VolumeConjecture.Modularity.Proofs.Effective.RegionSums
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistCostBound
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The numbers of a certificate of the levels on a region

Beside the covers of a plane certificate, the criterion over a region needs bounds of the heights,
of the sines, of the determinant and of the flux, and inequalities between the slacks and the
budget.  They follow from a comparison of rational numbers computed from a few numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.RegionNumbers`: the numbers.
* `VolumeConjecture.ModularityAux.RegionNumbers.check`: the comparison.
-/

open Finset VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (piUpper Between)

namespace VolumeConjecture.ModularityAux

/-- The numbers of the criterion over the region of a plane certificate.  The distance from the
ends is in grid steps, the levels off the inner region in units of `2⁻³⁰`. -/
structure RegionNumbers (n m : ℕ) where
  /-- The certificate of the levels. -/
  cert : PlaneCertificate n
  /-- The budget. -/
  budget : LatticeBudget
  /-- The logarithmic bounds of the sines on the region. -/
  logSine : Fin m → ℚ
  /-- The same away from the ends. -/
  edgeLogSine : Fin m → ℚ
  /-- The same at the saddle. -/
  centreLogSine : Fin m → ℚ
  /-- The distance from the ends. -/
  edge : ℕ
  /-- The level off the inner region. -/
  outerLevel : ℕ
  /-- The level nearer to the ends. -/
  edgeLevel : ℕ
  /-- The constant at the saddle. -/
  centre : ℚ

variable {n : ℕ}

/-- The greatest absolute value in an interval, for a form on a box shifted by an interval. -/
def formAbs (c : Fin n → ℤ) (off : ℤ × ℤ) (b : IntBox) : ℤ :=
  max |off.1 + lowerForm c b| |off.2 + upperForm c b|

/-- The displacement of an argument in absolute value. -/
def shiftAbs (T : DilogTerm n) : ℚ :=
  |((2 * T.offset + 1 - ∑ i, T.coeff i : ℤ) : ℚ) / 2|

/-- The gain of a symbol in the order. -/
def gainOf (T : DilogTerm n) : ℚ :=
  max 0 (-((T.sign : ℚ) * (((2 * T.offset + 1 - ∑ i, T.coeff i : ℤ) : ℚ) / 2)))

/-- The bound of the slope of the phase of order `N`. -/
def weightRat (D : DilogData n) (i : Fin n) : ℚ := ∑ l, |D.quad i l + D.quad l i| + |D.linN i|

/-- The slope of the phase of order one in absolute value. -/
def slopeAbs (D : DilogData n) (i : Fin n) : ℚ :=
  |D.lin i - (∑ l, (D.quad i l + D.quad l i)) / 2|

/-- An upper bound of `2 π` times the tilt of the phase on the cube, at the displacement `v`. -/
def tiltUpper (D : DilogData n) (im : IntBox) : ℚ :=
  2 * piUpper * max 0 (∑ l, max 0 (∑ i, scaleUpper (-(D.quad i l + D.quad l i))
    (coordInterval im i)) + ∑ i, scaleUpper (-D.linN i) (coordInterval im i))

/-- The sine at both ends of an interval widened by the displacement is at least `exp (-L) / 2`. -/
def sineCheck (L : ℚ) (a : ℚ × ℚ) (s : ℚ) : Bool :=
  decide (6931471808 / 10000000000 ≤ L) && decide (0 < a.1 - s) && decide (a.2 + s < 1) &&
    decide (a.1 ≤ a.2) && decide (expNegUpper L ≤ 2 * sinPiLower (a.1 - s)) &&
    decide (expNegUpper L ≤ 2 * sinPiLower (a.2 + s))

namespace RegionNumbers

variable (D : DilogData n) (X : RegionNumbers n D.numTerms)

/-- The region as a box of integers. -/
def regionBox : IntBox := X.cert.region.map fun I => ((I.1 : ℤ), (I.2 : ℤ))

/-- The height of the lines. -/
def lineHeight : ℚ := (X.cert.height : ℚ) / 2 ^ 20

/-- The bound of one height over the region. -/
def heightBound (i : Fin n) : ℚ :=
  max (lineHeight D X)
      ((formAbs (X.cert.plane.slant i) (X.cert.plane.offset i) (regionBox D X) : ℚ) / 2 ^ 20) +
    coordAbs X.cert.plane.saddleIm i / X.budget.level

/-- The bound of the height of one argument over the region. -/
def dirBound (j : Fin D.numTerms) : ℚ :=
  let T := D.term j
  max (lineHeight D X * (Finset.univ.sup fun i => (T.coeff i).natAbs : ℕ))
      ((formAbs (X.cert.plane.dirSlope T.coeff)
        (lowerForm T.coeff X.cert.plane.offsetBox, upperForm T.coeff X.cert.plane.offsetBox)
        (regionBox D X) : ℚ) / 2 ^ 20) +
    dirAbs T X.cert.plane.saddleIm / X.budget.level

/-- The costs of the symbols in both slacks. -/
def symbolSlack (Y L dd : Fin D.numTerms → ℚ) : ℚ :=
  ∑ j, |((D.term j).sign : ℚ)| *
    (piUpper * expUpper (piUpper * Y j + L j) / (10 * X.budget.level) +
      shiftAbs (D.term j) * (L j + 2 * piUpper * Y j) + piUpper * dd j)

/-- The bound of `tubeSlack`. -/
def tubeUpper (Y L dd : Fin D.numTerms → ℚ) (H d : Fin n → ℚ) : ℚ :=
  symbolSlack D X Y L dd +
    2 * piUpper * (∑ i, weightRat D i * d i + ∑ i, slopeAbs D i * H i)

/-- The bound of `tiltSlack`. -/
def tiltSlackUpper (Y L dd : Fin D.numTerms → ℚ) (d : Fin n → ℚ) : ℚ :=
  symbolSlack D X Y L dd + 2 * piUpper * (∑ i, slopeAbs D i * d i) / X.budget.level

/-- The heights of the arguments of the saddle's imaginary part. -/
def saddleDir (j : Fin D.numTerms) : ℚ := dirAbs (D.term j) X.cert.plane.saddleIm

/-- The saddle's imaginary part in absolute value. -/
def saddleAbs (i : Fin n) : ℚ := coordAbs X.cert.plane.saddleIm i

/-- The bounds of the entries of `1 + i s A`. -/
def entryBound (i k : Fin n) : ℚ :=
  if i = k then 1 + ((X.cert.plane.slant i k : ℚ) / 2 ^ 12) ^ 2 / 2
  else |(X.cert.plane.slant i k : ℚ) / 2 ^ 12|

/-- The bound of the flux through one facet. -/
def fluxBound (j : Fin n) : ℚ :=
  ∑ k, ((Matrix.of (entryBound D X)).updateRow k (Pi.single j 1)).permanent * heightBound D X k

/-- The determinant of `2¹² (1 + i A)`. -/
def gaussDet : GaussianInt :=
  (Matrix.of fun i k : Fin n =>
    (⟨if i = k then 4096 else 0, X.cert.plane.slant i k⟩ : GaussianInt)).det

/-- The intervals of the arguments keep the distance that the bounds of the sines ask. -/
def rangeCheck : Bool :=
  (List.finRange n).all (fun i => decide (256 ≤ X.budget.level * (X.cert.region.getD i (0, 0)).1) &&
    decide (0 ≤ (X.cert.plane.saddleRe.range i).1) &&
    decide ((X.cert.plane.saddleRe.range i).2 ≤ 2 ^ 17)) &&
  (List.finRange D.numTerms).all fun j =>
    let T := D.term j
    let s := shiftAbs T / X.budget.level
    let lo : ℚ := ((X.cert.argRegion.getD j (0, 0)).1 : ℚ) / 256
    let hi : ℚ := ((X.cert.argRegion.getD j (0, 0)).2 : ℚ) / 256
    decide (s + 1 / (2 * X.budget.level) ≤ lo) &&
      decide (hi ≤ 1 - (s + 1 / (2 * X.budget.level))) &&
      sineCheck (X.logSine j) (lo, hi) s &&
      sineCheck (X.edgeLogSine j) ((X.edge : ℚ) / 256, 1 - (X.edge : ℚ) / 256) s &&
      sineCheck (X.centreLogSine j) (argInterval T X.cert.plane.saddleRe) s &&
      decide (shiftAbs T + 1 / 2 ≤ (X.edge : ℚ) / 256 * X.budget.level) &&
      decide (shiftAbs T ≤ X.budget.level) &&
      decide (|T.offset - T.atN| < (X.budget.level : ℤ))

/-- The heights, the volume, the flux and the determinant are within the budget. -/
def shapeCheck : Bool :=
  decide (256 ≤ X.budget.level) && decide (256 ≤ X.edge * X.budget.level) &&
    decide (0 < X.cert.height) && decide (lineHeight D X ≤ X.budget.height) &&
    decide (1 ≤ 6 * (X.budget.level : ℚ) * lineHeight D X) &&
    decide (∏ i : Fin n, max 0 ((((X.cert.region.getD i (0, 0)).2 : ℚ) -
      (X.cert.region.getD i (0, 0)).1) / 256) ≤ X.budget.volume) &&
    ((List.finRange n).all fun j => decide (fluxBound D X j ≤ X.budget.flux)) &&
    decide (0 ≤ X.budget.det) &&
    decide ((X.budget.det * 4096 ^ n) ^ 2 ≤
      ((gaussDet D X).re : ℚ) ^ 2 + ((gaussDet D X).im : ℚ) ^ 2)

/-- The slacks, the orders and the rates are within the budget. -/
def budgetCheck : Bool :=
  let P := X.budget
  let lev : ℕ → ℚ := fun k => (k : ℚ) / 2 ^ 30
  let z : Fin D.numTerms → ℚ := fun _ => 0
  let o : Fin n → ℚ := fun _ => 0
  let Y := dirBound D X
  let H := heightBound D X
  let re := X.cert.plane.saddleRe
  let im := X.cert.plane.saddleIm
  let edgeSlack := P.outside.slack + P.level * (lev X.outerLevel - lev X.edgeLevel)
  decide (tubeUpper D X (saddleDir D X) X.centreLogSine z (saddleAbs D X) o ≤ X.centre) &&
    decide (tubeUpper D X Y X.logSine (saddleDir D X) H (saddleAbs D X) + X.centre ≤
      P.facets.slack) &&
    decide (tubeUpper D X Y X.logSine z H o + X.centre ≤ P.plane.slack) &&
    decide (tiltSlackUpper D X Y X.edgeLogSine z o + X.centre ≤ P.outside.slack) &&
    decide (tiltSlackUpper D X Y X.edgeLogSine (saddleDir D X) (saddleAbs D X) + tiltUpper D im +
      X.centre ≤ P.outside.slack) &&
    decide (∑ j, slackOneUpper (D.term j) + X.centre ≤ edgeSlack) &&
    twistCostValid D re && decide (twistCostUpper D re im + X.centre ≤ edgeSlack) &&
    decide (∑ j, gainOf (D.term j) ≤ (P.outside.order : ℚ) / 2) &&
    decide (X.edgeLevel ≤ X.outerLevel) && decide (X.outerLevel ≤ X.cert.level) &&
    decide (P.outside.rate ≤ lev X.cert.saddleLevel - lev X.outerLevel) &&
    decide (P.facets.rate ≤ lev X.cert.saddleLevel - lev X.cert.level) &&
    decide (P.plane.rate ≤ lev X.cert.saddleLevel - lev X.cert.planeLevel)

/-- The comparison. -/
def check : Bool :=
  X.budget.check n && X.rangeCheck D && X.shapeCheck D && X.budgetCheck D

end RegionNumbers

end VolumeConjecture.ModularityAux
