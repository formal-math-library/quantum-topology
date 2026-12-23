/-
A decidable certificate of the numbers of a core estimate.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreArithmetic
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CorePlane
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneData
import Canon.VolumeConjecture.Modularity.Proofs.Effective.RationalBounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SaddleCertificate

/-!
# A certificate of the core of an effective saddle estimate

At a saddle given by a root of the gluing equations every form of the core estimate is an integral
combination of powers of `π`, entries of the plane and the values `e / (1 - e)` at the exponentials
`e` of the arguments.  These values are near pairs of rationals, checked on balls in the field, so
that the hypotheses of the estimate and a bound of its loss are decided in rational numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.CoreCertificate`: the numbers; `CoreCertificate.check`: the test.
* `CoreCertificate.toBudget`, `CoreCertificate.lossUpper`: the budget and the bound of its loss.

## Main results

* `CoreCertificate.holds`, `CoreCertificate.loss_le`, `CoreCertificate.le_abs_det_mul`
-/

noncomputable section

open Finset Matrix VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (piLower piUpper)
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- The numbers of a core estimate: the level, the basis `B` of the plane, pairs near the values
`e / (1 - e)` with their errors, half widths of the ranges over the ball and of the slabs, the
bounds of the forms, the cubic form in units of `π² / 2²⁰` with its error, and the shares, tails
and bounds of the square roots. -/
structure CoreCertificate (n m : ℕ) where
  /-- The first level. -/
  level : ℕ
  /-- The matrix `B`. -/
  basis : Fin n → Fin n → ℚ
  /-- The pairs near `e / (1 - e)`. -/
  value : Fin m → ℚ × ℚ
  /-- Their errors. -/
  error : Fin m → ℚ
  /-- Half widths of the real parts over the ball. -/
  halfRe : Fin m → ℚ
  /-- Half widths of the imaginary parts over the ball. -/
  halfIm : Fin m → ℚ
  /-- Half widths of the slabs. -/
  slab : Fin m → ℚ
  /-- Lower bounds of the modulus of the sine in the slabs, at most the square roots of the sums
  of the squares of the bounds of the sine and of the hyperbolic sine. -/
  slabModulus : Fin m → ℚ
  /-- The square of the radius of the ball. -/
  radiusSq : ℚ
  /-- The decay of the potential. -/
  decay : ℚ
  /-- The decay of the bound of the exponential. -/
  rate : ℚ
  /-- The error of the real part of the Hessian form. -/
  hessRe : ℚ
  /-- The error of its imaginary part. -/
  hessIm : ℚ
  /-- The bound of the real part of the quadratic form of order `N⁰`. -/
  quadRe : ℚ
  /-- The bound of its imaginary part. -/
  quadIm : ℚ
  /-- The cubic form. -/
  cubic : Fin n → Fin n → Fin n → ℤ
  /-- The error of the cubic form. -/
  cubicErr : ℕ
  /-- The share of the linear form. -/
  shareLinear : ℚ
  /-- The share of the cubic form. -/
  shareCubic : ℚ
  /-- The share of the constant. -/
  shareConst : ℚ
  /-- The share of the quadratic forms. -/
  shareQuad : ℚ
  /-- The shares of the fourth powers. -/
  shareQuartic : Fin m → ℚ
  /-- The shares of the lengths. -/
  shareLength : Fin m → ℚ
  /-- The free share of the tail of the main term. -/
  tail : ℚ
  /-- The free share of the tail of the bound. -/
  tailBound : ℚ
  /-- A bound of `√(1 / rate)`. -/
  rootRate : ℚ
  /-- A bound of `√(1 / tail)`. -/
  rootTail : ℚ
  /-- A bound of `√(1 / tailBound)`. -/
  rootTailBound : ℚ
  /-- The orders of the moments of the tail of the main term. -/
  order : Fin m → ℕ
  /-- The orders of the moments of the tail of the bound. -/
  orderBound : Fin m → ℕ

namespace CoreCertificate

open RatPair

variable {n : ℕ} {D : DilogData n} (C : CoreCertificate n D.numTerms) (S : SaddleData n)
  (P : PlaneData n)

/-- The matrix `B` over the reals. -/
def basisMatrix : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i a => (C.basis i a : ℝ)

/-- An entry of `(1 + i A) B`. -/
def entry (i a : Fin n) : ℚ × ℚ :=
  (C.basis i a, (∑ l, (P.slant i l : ℚ) * C.basis l a) / 2 ^ 12)

/-- The linear form of an argument along the plane. -/
def dir (j : Fin D.numTerms) (a : Fin n) : ℚ × ℚ :=
  (∑ i, if (D.term j).coeff i = 0 then 0 else ((D.term j).coeff i : ℚ) * (C.entry P i a).1,
    ∑ i, if (D.term j).coeff i = 0 then 0 else ((D.term j).coeff i : ℚ) * (C.entry P i a).2)

variable (D) in
/-- The displacement of an argument. -/
def shiftRat (j : Fin D.numTerms) : ℚ :=
  ((2 * (D.term j).offset + 1 - ∑ i, (D.term j).coeff i : ℤ) : ℚ) / 2

variable (D) in
/-- The gradient of the phase of order `N⁰`. -/
def slopeRat (i : Fin n) : ℚ := D.lin i - (∑ l, (D.quad i l + D.quad l i)) / 2

/-! ### The forms -/

/-- The coefficient of a value in the Hessian form, in units of `2 π i`. -/
def hessCoeff (j : Fin D.numTerms) (a b : Fin n) : ℚ × ℚ :=
  RatPair.mul (-((D.term j).sign : ℚ), 0) (RatPair.mul (C.dir P j a) (C.dir P j b))

/-- The part of the phase in the Hessian form, symmetric in the two indices. -/
def hessPhase (a b : Fin n) : ℚ × ℚ :=
  ∑ i, ∑ l, if D.quad i l + D.quad l i = 0 then 0 else
    RatPair.mul (D.quad i l + D.quad l i, 0) (RatPair.mul (C.entry P i a) (C.entry P l b))

/-- The centre of an entry of the Hessian form. -/
def hessCentre (a b : Fin n) : ℚ × ℚ :=
  C.hessPhase P a b + ∑ j, RatPair.mul (C.hessCoeff P j a b) (C.value j)

/-- The error of an entry of the Hessian form. -/
def hessRad (a b : Fin n) : ℚ := ∑ j, absBound (C.hessCoeff P j a b) * C.error j

/-- A bound of the real part of an entry of the Hessian form plus the identity. -/
def hessReEntry (a b : Fin n) : ℚ :=
  let t := 2 * (C.hessCentre P a b).2
  let δ : ℚ := if a = b then 1 else 0
  max |δ - piLower * t| |δ - piUpper * t| + 2 * piUpper * C.hessRad P a b

/-- A bound of the imaginary part of an entry of the Hessian form. -/
def hessImEntry (a b : Fin n) : ℚ :=
  2 * piUpper * (|(C.hessCentre P a b).1| + C.hessRad P a b)

/-- The pair near `e / (1 - e)²`. -/
def valueSq (j : Fin D.numTerms) : ℚ × ℚ := RatPair.mul (C.value j) (C.value j + (1, 0))

/-- Its error. -/
def errorSq (j : Fin D.numTerms) : ℚ :=
  C.error j * (1 + 2 * absBound (C.value j) + C.error j)

/-- The coefficient of a value in the quadratic form of order `N⁰`, in units of `π²`. -/
def extraCoeff (j : Fin D.numTerms) (a b : Fin n) : ℚ × ℚ :=
  RatPair.mul (-2 * (D.term j).sign * shiftRat D j, 0)
    (RatPair.mul (C.dir P j a) (C.dir P j b))

/-- The centre of an entry of the quadratic form of order `N⁰`. -/
def extraCentre (a b : Fin n) : ℚ × ℚ :=
  ∑ j, RatPair.mul (C.extraCoeff P j a b) (C.valueSq j)

/-- The error of an entry of the quadratic form of order `N⁰`. -/
def extraRad (a b : Fin n) : ℚ := ∑ j, absBound (C.extraCoeff P j a b) * C.errorSq j

/-- A bound of the real part of an entry of the quadratic form of order `N⁰`. -/
def extraReEntry (a b : Fin n) : ℚ :=
  piUpper ^ 2 * (|(C.extraCentre P a b).1| + C.extraRad P a b)

/-- A bound of the imaginary part of an entry of the quadratic form of order `N⁰`. -/
def extraImEntry (a b : Fin n) : ℚ :=
  piUpper ^ 2 * (|(C.extraCentre P a b).2| + C.extraRad P a b)

/-- The coefficient of a value in the linear form, in units of `2 π i`. -/
def linCoeff (j : Fin D.numTerms) (a : Fin n) : ℚ × ℚ :=
  RatPair.mul (-((D.term j).sign : ℚ) * shiftRat D j, 0) (C.dir P j a)

/-- The centre of an entry of the linear form. -/
def linCentre (a : Fin n) : ℚ × ℚ :=
  ∑ i, RatPair.mul (slopeRat D i, 0) (C.entry P i a) +
    ∑ j, RatPair.mul (C.linCoeff P j a) (C.value j)

/-- The error of an entry of the linear form. -/
def linRad (a : Fin n) : ℚ := ∑ j, absBound (C.linCoeff P j a) * C.error j

/-- A bound of the square of the real part of the linear form. -/
def linReSq : ℚ := 4 * piUpper ^ 2 * ∑ a, (|(C.linCentre P a).2| + C.linRad P a) ^ 2

/-- A bound of the square of the imaginary part of the linear form. -/
def linImSq : ℚ := 4 * piUpper ^ 2 * ∑ a, (|(C.linCentre P a).1| + C.linRad P a) ^ 2

/-- The coefficient of a value in the cubic form, in units of `π²`. -/
def cubicPair (j : Fin D.numTerms) (a b c : Fin n) : ℚ × ℚ :=
  RatPair.mul (2 / 3 * (D.term j).sign, 0)
    (RatPair.mul (RatPair.mul (C.dir P j a) (C.dir P j b)) (C.dir P j c))

/-- The test of one entry of the cubic form. -/
def cubicTest (a b c : Fin n) : Bool :=
  decide (|(∑ j, RatPair.mul (C.cubicPair P j a b c) (C.valueSq j)).2 * 2 ^ 20 - C.cubic a b c| +
    (∑ j, absBound (C.cubicPair P j a b c) * C.errorSq j) * 2 ^ 20 ≤ (C.cubicErr : ℚ))

/-- The second moment of two symmetric cubic forms. -/
def pairing (f g : Fin n → Fin n → Fin n → ℤ) : ℤ :=
  6 * (∑ x, ∑ y, ∑ z, f x y z * g x y z) + 9 * ∑ a, (∑ b, f a b b) * ∑ b, g a b b

/-- The bound of the second moment of the cubic form. -/
def cubicMoment : ℤ :=
  pairing C.cubic C.cubic + C.cubicErr * (pairing (fun a b c => |C.cubic a b c|) (fun _ _ _ => 1) +
    pairing (fun _ _ _ => 1) fun a b c => |C.cubic a b c|) +
      C.cubicErr ^ 2 * pairing (n := n) (fun _ _ _ => 1) fun _ _ _ => 1

/-! ### The arguments -/

/-- A bound of the squared length of the linear form of an argument. -/
def sq (j : Fin D.numTerms) : ℚ := ∑ a, ((C.dir P j a).1 ^ 2 + (C.dir P j a).2 ^ 2)

/-- The squared length of its real part. -/
def sqRe (j : Fin D.numTerms) : ℚ := ∑ a, (C.dir P j a).1 ^ 2

/-- The lower end of the real part of an argument at the saddle. -/
def centreLeft (j : Fin D.numTerms) : ℚ := (S.strandInterval D j).1 / 2 ^ (argPrecision + 1)

/-- The upper end. -/
def centreRight (j : Fin D.numTerms) : ℚ := (S.strandInterval D j).2 / 2 ^ (argPrecision + 1)

/-- A lower bound of the sine over the displaced range of half width `r`. -/
def sinRange (j : Fin D.numTerms) (r : ℚ) : ℚ :=
  min (sinPiLower (centreLeft S j - (r + |shiftRat D j| / C.level)))
    (sinPiLower (centreRight S j + (r + |shiftRat D j| / C.level)))

/-- The displaced range of half width `r` lies in the unit interval. -/
def rangeTest (j : Fin D.numTerms) (r : ℚ) : Bool :=
  decide (0 < centreLeft S j - (r + |shiftRat D j| / C.level) ∧
    centreRight S j + (r + |shiftRat D j| / C.level) < 1 ∧ 0 < C.sinRange S j r)

/-- A lower bound of the sine at the saddle. -/
def sinCentre (j : Fin D.numTerms) : ℚ :=
  min (sinPiLower (centreLeft S j)) (sinPiLower (centreRight S j))

/-- The lowest imaginary part of an argument over the ball. -/
def lowest (j : Fin D.numTerms) : ℚ :=
  (lowerForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 - C.halfIm j

/-- The highest imaginary part of an argument over the ball. -/
def highest (j : Fin D.numTerms) : ℚ :=
  (upperForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 + C.halfIm j

/-- A lower bound of the hyperbolic sine of the imaginary part over the ball. -/
def height (j : Fin D.numTerms) : ℚ :=
  piLower * max 0 (max (C.lowest P j) (-C.highest P j))

/-- A lower bound of the squared modulus of the sine over the ball. -/
def den (j : Fin D.numTerms) : ℚ :=
  C.sinRange S j (C.halfRe j) ^ 2 + C.height P j ^ 2

/-- The bounds of an argument. -/
def termBound (j : Fin D.numTerms) : CoreTerm where
  re := C.halfRe j
  im := C.halfIm j
  sinBall := C.sinRange S j (C.halfRe j)
  low := C.lowest P j
  den := C.den S P j
  height := C.height P j
  sinCentre := sinCentre S j
  sinSlab := C.sinRange S j (C.slab j)
  slab := C.slab j
  sq := C.sq P j
  sqRe := C.sqRe P j

/-- An upper bound of `CoreTerm.derivBound`. -/
def derivUpper (j : Fin D.numTerms) : ℚ :=
  piUpper * expUpper (max (-(piLower * C.lowest P j)) (-(piUpper * C.lowest P j))) /
    C.sinRange S j (C.halfRe j)

/-- An upper bound of `CoreTerm.quarticBound`. -/
def quarticUpper (j : Fin D.numTerms) : ℚ :=
  piUpper ^ 3 / 12 *
    min (4 / (5 * sinCentre S j ^ 3) + 1 / (5 * C.sinRange S j (C.slab j) ^ 3))
      ((1 + C.height P j ^ 2 / 2) / C.slabModulus j ^ 3)

/-- An upper bound of `quarticCoeff` times the square of the length. -/
def quarticSqUpper (j : Fin D.numTerms) : ℚ :=
  |((D.term j).sign : ℚ)| * C.quarticUpper S P j * (125 / 64) * C.sq P j ^ 2

/-- An upper bound of `cubicCoeff`. -/
def cubicUpper (j : Fin D.numTerms) : ℚ :=
  |((D.term j).sign : ℚ)| * shiftRat D j ^ 2 * (piUpper ^ 2 / (2 * sinCentre S j ^ 2)) / C.level

/-- An upper bound of `ballConst`. -/
def ballUpper : ℚ :=
  (∑ j, |((D.term j).sign : ℚ)| * C.derivUpper S P j * (shiftRat D j ^ 2 + 1 / 10)) / C.level

/-- An upper bound of `decayLoss`. -/
def decayUpper : ℚ :=
  (∑ j, |((D.term j).sign : ℚ)| * |shiftRat D j| * (piUpper ^ 2 / C.den S P j) * C.sq P j) /
    C.level

/-- An upper bound of `slabConst`. -/
def slabUpper : ℚ :=
  ∑ j, |((D.term j).sign : ℚ)| * (C.derivUpper S P j / (10 * C.level) +
    C.quarticUpper S P j * 126 * shiftRat D j ^ 4 / (C.level : ℚ) ^ 3)

/-! ### The test -/

/-- The test of a pair near `e / (1 - e)`. -/
def valueTest (j : Fin D.numTerms) : Bool :=
  let A := S.root.eltBall (S.symbolFrac D j).1
  let B := S.root.eltBall (S.oneSubFrac D j).1
  decide (0 ≤ C.error j ∧
    absBound (((A.re : ℚ), (A.im : ℚ)) - RatPair.mul (C.value j) ((B.re : ℚ), (B.im : ℚ))) +
        A.rad + absBound (C.value j) * B.rad ≤
      C.error j * (max |(B.re : ℚ)| |(B.im : ℚ)| - B.rad))

/-- The test of the bounds of an argument. -/
def termTest (j : Fin D.numTerms) : Bool :=
  C.valueTest S j && C.rangeTest S j (C.halfRe j) && C.rangeTest S j (C.slab j) &&
  decide (0 ≤ C.halfRe j ∧ C.sqRe P j * C.radiusSq ≤ C.halfRe j ^ 2 ∧ 0 ≤ C.halfIm j ∧
    (∑ a, (C.dir P j a).2 ^ 2) * C.radiusSq ≤ C.halfIm j ^ 2 ∧ 0 < C.slab j ∧
    0 < sinCentre S j ∧ 0 < C.slabModulus j ∧
    C.slabModulus j ^ 2 ≤ C.sinRange S j (C.slab j) ^ 2 + C.height P j ^ 2 ∧
    0 < C.shareQuartic j ∧
    105 * C.quarticSqUpper S P j ^ 2 ≤
      (C.rate ^ 2 * C.level * C.shareQuartic j) ^ 2 ∧
    0 < C.shareLength j ∧
    C.cubicUpper S j ^ 2 * C.sq P j ≤ C.rate * C.level * C.shareLength j ^ 2)

/-- The test of the bounds of the forms. -/
def formTest : Bool :=
  decide (∀ a, ∑ b, C.hessReEntry P a b ≤ C.hessRe ∧ ∑ b, C.hessImEntry P a b ≤ C.hessIm ∧
    ∑ b, C.extraReEntry P a b ≤ C.quadRe ∧ ∑ b, C.extraImEntry P a b ≤ C.quadIm) &&
  decide (∀ a b c, C.cubic a b c = C.cubic b a c ∧ C.cubic a b c = C.cubic a c b) &&
  decide (∀ a b c, a ≤ b → b ≤ c → C.cubicTest P a b c = true)

/-- The test of the shares. -/
def shareTest : Bool :=
  decide (0 ≤ C.radiusSq ∧ 0 < C.rate ∧ 0 < C.level ∧
    0 ≤ C.hessRe ∧ 0 ≤ C.hessIm ∧ 0 ≤ C.quadRe ∧ 0 ≤ C.quadIm ∧
    C.rate + C.linReSq P / C.level + C.decayUpper S P ≤ C.decay) &&
  decide (0 < C.shareLinear ∧ C.linImSq P ≤ C.rate * C.level * C.shareLinear ^ 2 ∧
    0 < C.shareCubic ∧ piUpper ^ 4 * (|C.cubicMoment| : ℤ) / 2 ^ 40 ≤
      C.rate ^ 3 * C.level * C.shareCubic ^ 2 ∧
    0 < C.shareConst ∧ C.slabUpper S P ≤ C.shareConst ∧
    0 < C.shareQuad ∧ (n : ℚ) * (n + 2) * (C.hessIm / 2 + C.quadIm / C.level) ^ 2 ≤
      (C.rate * C.shareQuad) ^ 2) &&
  decide (0 < C.tail ∧ C.tail ≤ 1 ∧ 0 < C.tailBound ∧ C.tailBound ≤ 1 ∧
    0 ≤ C.rootRate ∧ 1 ≤ C.rate * C.rootRate ^ 2 ∧
    0 ≤ C.rootTail ∧ 1 ≤ C.tail * C.rootTail ^ 2 ∧
    0 ≤ C.rootTailBound ∧ 1 ≤ C.tailBound * C.rootTailBound ^ 2)

/-- The test of the certificate. -/
def check : Bool :=
  decide (∀ k : Fin n, S.checkIm k (P.saddleIm.range k) = true) &&
  decide (∀ j, C.termTest S P j = true) && C.formTest P && C.shareTest S P

/-- The budget of the certificate. -/
def toBudget : CoreBudget D.numTerms where
  term := C.termBound S P
  decay := C.decay
  rate := C.rate
  radiusSq := C.radiusSq
  hessRe := C.hessRe
  hessIm := C.hessIm
  quadRe := C.quadRe
  quadIm := C.quadIm
  shareLinear := C.shareLinear
  shareCubic := C.shareCubic
  shareConst := C.shareConst
  shareQuad := C.shareQuad
  shareQuartic j := C.shareQuartic j
  shareLength j := C.shareLength j
  tail := C.tail
  tailBound := C.tailBound
  order := C.order
  orderBound := C.orderBound

/-- An upper bound of a share of a tail. -/
def tailUpper (M s root : ℚ) (m : Fin D.numTerms → ℕ) : ℚ :=
  expNegUpper ((1 - s) * M / 2 * C.radiusSq) * root ^ n +
    ∑ j, (gaussianMoment (2 * m j) : ℚ) * (C.sqRe P j / (M * C.slab j ^ 2)) ^ m j

/-- An upper bound of the loss. -/
def lossUpper : ℚ :=
  C.slabUpper S P + C.hessRe / 2 * n + C.quadRe * n / C.level +
    3 * (∑ j, C.quarticSqUpper S P j) / C.level +
    C.tailUpper P C.level C.tail C.rootTail C.order +
    expUpper (C.ballUpper S P) * C.rootRate ^ n *
      ((C.shareLinear + C.shareCubic + C.shareConst + C.shareQuad + ∑ j, C.shareQuartic j +
          ∑ j, C.shareLength j) ^ 2 / 2 +
        C.tailUpper P (C.rate * C.level) C.tailBound C.rootTailBound C.orderBound)

/-! ### The values at the saddle -/

/-- The value `e / (1 - e)` at the exponential `e` of an argument at the saddle. -/
def saddleValue (u : ℂ) (j : Fin D.numTerms) : ℂ :=
  coeffValue u (S.symbolFrac D j).1 / coeffValue u (S.oneSubFrac D j).1

variable {C S P} {u : ℂ}

theorem saddleValue_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (j : Fin D.numTerms) :
    saddleValue S u j = Complex.exp (2 * π * Complex.I * (D.term j).arg (S.point u)) /
      (1 - Complex.exp (2 * π * Complex.I * (D.term j).arg (S.point u))) := by
  rw [SaddleData.exp_arg hu hS]
  have h := hS
  simp only [SaddleData.check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hne : coeffValue u (S.symbolFrac D j).2 ≠ 0 :=
    (hu.contains_eltBall _).ne_zero (h.1.2 j).2.1
  rw [← fracValue_oneSub hne, saddleValue, fracValue, fracValue,
    show (RootData.oneSub (S.symbolFrac D j)).2 = (S.symbolFrac D j).2 from rfl,
    div_div_div_cancel_right₀ hne]
  rfl

theorem logTermDeriv_arg (hu : S.root.IsRoot u) (hS : S.check D = true) (j : Fin D.numTerms) :
    Canon.FiveTwo.logTermDeriv ((D.term j).arg (S.point u)) =
      -(2 * π * Complex.I) * saddleValue S u j := by
  rw [saddleValue_eq hu hS, Canon.FiveTwo.logTermDeriv]
  ring

theorem pi_sq_div_sin_sq (hu : S.root.IsRoot u) (hS : S.check D = true) (j : Fin D.numTerms) :
    (π : ℂ) ^ 2 / Complex.sin (π * (D.term j).arg (S.point u)) ^ 2 =
      -4 * π ^ 2 * (saddleValue S u j * (1 + saddleValue S u j)) := by
  set t := (D.term j).arg (S.point u)
  have hd : t ∈ Canon.FiveTwo.strip := SaddleData.mem_domain hu hS j
  have hsin : Complex.sin (π * t) ≠ 0 := sin_pi_mul_ne_zero hd.1 hd.2
  have h := logTermDeriv_arg hu hS j
  rw [logTermDeriv_eq] at h
  set w := saddleValue S u j
  set E := Complex.exp (π * t * Complex.I)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hE : E = -2 * Complex.I * w * Complex.sin (π * t) := by
    rw [div_eq_iff hsin] at h
    refine mul_left_cancel₀ hπ ?_
    linear_combination h
  have h1 : Complex.exp (-(π * t * Complex.I)) * E = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hs : 2 * Complex.sin (π * t) =
      (Complex.exp (-(π * t * Complex.I)) - E) * Complex.I := by
    rw [Complex.sin, neg_mul (π * t) Complex.I]
    ring
  have key : -4 * (w * (1 + w)) * Complex.sin (π * t) ^ 2 = 1 := by
    rw [hE] at h1 hs
    linear_combination h1 - 2 * w * Complex.sin (π * t) * hs -
      4 * w ^ 2 * Complex.sin (π * t) ^ 2 * Complex.I_sq
  rw [div_eq_iff (pow_ne_zero 2 hsin)]
  linear_combination (-(π : ℂ) ^ 2) * key

theorem near_saddleValue (hu : S.root.IsRoot u) (hS : S.check D = true) {j : Fin D.numTerms}
    (h : C.valueTest S j = true) : Near (saddleValue S u j) (C.value j) (C.error j) := by
  simp only [valueTest, decide_eq_true_eq] at h
  obtain ⟨h0, h⟩ := h
  have hc := hS
  simp only [SaddleData.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  set A := S.root.eltBall (S.symbolFrac D j).1
  set B := S.root.eltBall (S.oneSubFrac D j).1
  set a := coeffValue u (S.symbolFrac D j).1
  set b := coeffValue u (S.oneSubFrac D j).1
  have hb0 : b ≠ 0 := (hu.contains_eltBall _).ne_zero (hc.1.2 j).1
  have hA : ‖a * (S.root.scale : ℂ) - RatPair.value ((A.re : ℚ), (A.im : ℚ))‖ ≤ A.rad := by
    refine le_of_eq_of_le ?_ (hu.contains_eltBall _)
    simp [value_eq, A, a]
  have hB : ‖b * (S.root.scale : ℂ) - RatPair.value ((B.re : ℚ), (B.im : ℚ))‖ ≤ B.rad := by
    refine le_of_eq_of_le ?_ (hu.contains_eltBall _)
    simp [value_eq, B, b]
  have hc0 : (0 : ℝ) < ‖b * (S.root.scale : ℂ)‖ :=
    norm_pos_iff.2 (mul_ne_zero hb0 (Nat.cast_ne_zero.2 S.root.scale_pos.ne'))
  have hlow : ((max |(B.re : ℚ)| |(B.im : ℚ)| - B.rad : ℚ) : ℝ) ≤
      ‖b * (S.root.scale : ℂ)‖ := by
    have h1 := norm_le_norm_add_norm_sub' (RatPair.value ((B.re : ℚ), (B.im : ℚ)))
      (b * (S.root.scale : ℂ))
    rw [norm_sub_rev] at h1
    push_cast
    rw [sub_le_iff_le_add, max_le_iff]
    constructor
    · refine le_trans ?_ ((Complex.abs_re_le_norm _).trans (h1.trans (by linarith)))
      simp [RatPair.value]
    · refine le_trans ?_ ((Complex.abs_im_le_norm _).trans (h1.trans (by linarith)))
      simp [RatPair.value]
  have hnum : ‖a * (S.root.scale : ℂ) - RatPair.value (C.value j) * (b * (S.root.scale : ℂ))‖ ≤
      ((C.error j : ℚ) : ℝ) * ‖b * (S.root.scale : ℂ)‖ := by
    refine le_trans ?_ (((Rat.cast_le (K := ℝ)).2 h).trans ?_)
    · have hd := norm_value_le
        ((((A.re : ℚ), (A.im : ℚ))) - RatPair.mul (C.value j) ((B.re : ℚ), (B.im : ℚ)))
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
      refine le_trans ?_ (add_le_add (add_le_add hd hA)
        (mul_le_mul (norm_value_le (C.value j)) hB (norm_nonneg _)
          (le_trans (norm_nonneg _) (norm_value_le _))))
      rw [← norm_mul]
      refine le_of_eq_of_le ?_ (norm_sub_le_of_le (norm_add_le _ _) le_rfl)
      congr 1
      simp [value_eq, RatPair.mul]
      ring_nf
      rw [Complex.I_sq]
      ring
    · rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left hlow (by exact_mod_cast h0)
  rw [Near, show saddleValue S u j - RatPair.value (C.value j) =
    (a * (S.root.scale : ℂ) - RatPair.value (C.value j) * (b * (S.root.scale : ℂ))) /
      (b * (S.root.scale : ℂ)) by
    rw [saddleValue, sub_div, mul_div_cancel_right₀ _ (norm_pos_iff.1 hc0),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.2 S.root.scale_pos.ne')],
    norm_div, div_le_iff₀ hc0]
  exact hnum

/-! ### The forms at the saddle -/

theorem planeMatrix_apply (i a : Fin n) :
    planeMatrix P.slantMatrix C.basisMatrix i a = RatPair.value (C.entry P i a) := by
  rw [planeMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  simp [value_eq, entry, basisMatrix, PlaneData.slantMatrix, Matrix.mul_apply, sum_div,
    div_mul_eq_mul_div, mul_comm Complex.I]

theorem planeDir_eq (j : Fin D.numTerms) (a : Fin n) :
    planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a = RatPair.value (C.dir P j a) := by
  have e : ∀ (k : ℤ) (q : ℚ), (if k = 0 then 0 else (k : ℚ) * q) = k * q := fun k q => by
    split_ifs with h <;> simp [h]
  simp only [planeDir, planeMatrix_apply, value_eq, dir, e, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_intCast, mul_add, sum_add_distrib, sum_mul, mul_assoc]

theorem shift_eq (j : Fin D.numTerms) : (D.term j).shift = (shiftRat D j : ℂ) := by
  simp [DilogTerm.shift, shiftRat]

theorem shift_re_eq (j : Fin D.numTerms) : ((D.term j).shift).re = (shiftRat D j : ℝ) := by
  rw [shift_eq, Complex.ratCast_re]

theorem sum_planeVec_mul (c : Fin n → Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) :
    ∑ i, ∑ l, c i l * (planeVec M w i * planeVec M w l) =
      ∑ a, ∑ b, (∑ i, ∑ l, c i l * (M i a * M l b)) * ((w a * w b : ℝ) : ℂ) := by
  simp only [planeVec, Matrix.mulVec, dotProduct, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  push_cast
  ring

theorem sum_dir_sq (g : Fin D.numTerms → ℂ) (p : Fin D.numTerms → Fin n → ℂ) (w : Fin n → ℝ) :
    ∑ j, g j * (∑ a, p j a * w a) ^ 2 =
      ∑ a, ∑ b, (∑ j, g j * (p j a * p j b)) * ((w a * w b : ℝ) : ℂ) := by
  simp only [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- An entry of the Hessian form in units of `2 π i`. -/
def hessExact (C : CoreCertificate n D.numTerms) (u : ℂ) (P : PlaneData n) (S : SaddleData n)
    (a b : Fin n) : ℂ :=
  RatPair.value (C.hessPhase P a b) +
    ∑ j, RatPair.value (C.hessCoeff P j a b) * saddleValue S u j

theorem lineDeriv2_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (w : Fin n → ℝ) :
    D.lineDeriv2 (S.point u) (planeVec (planeMatrix P.slantMatrix C.basisMatrix) w) =
      2 * π * Complex.I * ∑ a, ∑ b, C.hessExact u P S a b * ((w a * w b : ℝ) : ℂ) := by
  simp only [DilogData.lineDeriv2, sum_coeff_mul_planeVec, logTermDeriv_arg hu hS, planeDir_eq]
  set M := planeMatrix P.slantMatrix C.basisMatrix
  rw [show (2 : ℂ) * ∑ i, ∑ l, (D.quad i l : ℂ) * (planeVec M w i * planeVec M w l) =
      ∑ i, ∑ l, ((D.quad i l : ℂ) + D.quad l i) * (planeVec M w i * planeVec M w l) by
      simp only [two_mul, add_mul, sum_add_distrib]
      refine congrArg _ ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring,
    sum_planeVec_mul]
  simp only [← mul_assoc]
  rw [sum_dir_sq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have e : ∀ (q : ℚ) (x : ℚ × ℚ),
      (if q = 0 then 0 else RatPair.mul (q, 0) x) = RatPair.mul (q, 0) x := fun q x => by
    split_ifs with h
    · ext <;> simp [h, RatPair.mul]
    · rfl
  simp only [M, planeMatrix_apply, hessExact, hessPhase, e, hessCoeff, value_sum, value_mul,
    value_ofRat, add_mul, mul_add, mul_sum, sum_mul]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    push_cast
    ring
  · refine sum_congr rfl fun j _ => ?_
    push_cast
    ring

/-- An entry of the quadratic form of order `N⁰` in units of `π²`. -/
def extraExact (C : CoreCertificate n D.numTerms) (u : ℂ) (P : PlaneData n) (S : SaddleData n)
    (a b : Fin n) : ℂ :=
  ∑ j, RatPair.value (C.extraCoeff P j a b) * (saddleValue S u j * (1 + saddleValue S u j))

theorem quadExtra_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (w : Fin n → ℝ) :
    quadExtra D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) w =
      (π : ℂ) ^ 2 * ∑ a, ∑ b, C.extraExact u P S a b * ((w a * w b : ℝ) : ℂ) := by
  rw [quadExtra, sum_dir_sq, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [extraExact, planeDir_eq, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [extraCoeff, value_mul, value_ofRat, shift_eq, mul_comm (2 : ℂ) (Complex.sin _ ^ 2),
    ← div_div, pi_sq_div_sin_sq hu hS]
  push_cast
  ring

/-- An entry of the linear form in units of `2 π i`. -/
def linExact (C : CoreCertificate n D.numTerms) (u : ℂ) (P : PlaneData n) (S : SaddleData n)
    (a : Fin n) : ℂ :=
  RatPair.value (∑ i, RatPair.mul (slopeRat D i, 0) (C.entry P i a)) +
    ∑ j, RatPair.value (C.linCoeff P j a) * saddleValue S u j

theorem linearVec_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (a : Fin n) :
    linearVec D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a =
      2 * π * Complex.I * C.linExact u P S a := by
  have hs : ∀ i, (D.phaseSlope i : ℂ) = (slopeRat D i : ℂ) := fun i => by
    simp [DilogData.phaseSlope, slopeRat]
  simp only [linearVec, linExact, planeMatrix_apply, planeDir_eq, logTermDeriv_arg hu hS, shift_eq,
    hs, linCoeff, value_sum, value_mul, value_ofRat, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem cubicTensor_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (a b c : Fin n) :
    cubicTensor D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c =
      π ^ 2 * (∑ j, RatPair.value (C.cubicPair P j a b c) *
        (saddleValue S u j * (1 + saddleValue S u j))).im := by
  rw [cubicTensor, ← Complex.neg_im, ← Complex.im_ofReal_mul, ← sum_neg_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [cubicPair, value_mul, value_ofRat, planeDir_eq,
    mul_comm (6 : ℂ) (Complex.sin _ ^ 2), ← div_div, pi_sq_div_sin_sq hu hS]
  push_cast
  ring

theorem near_hessExact (hv : ∀ j, Near (saddleValue S u j) (C.value j)
    (C.error j)) (a b : Fin n) :
    Near (C.hessExact u P S a b) (C.hessCentre P a b) (C.hessRad P a b) :=
  (near_sum univ fun j _ => (hv j).mul_left _).add_left _

theorem near_extraExact (hv : ∀ j, Near (saddleValue S u j) (C.value j) (C.error j))
    (a b : Fin n) : Near (C.extraExact u P S a b) (C.extraCentre P a b) (C.extraRad P a b) :=
  near_sum univ fun j _ => (hv j).mul_one_add.mul_left _

theorem near_linExact (hv : ∀ j, Near (saddleValue S u j) (C.value j) (C.error j)) (a : Fin n) :
    Near (C.linExact u P S a) (C.linCentre P a) (C.linRad P a) :=
  (near_sum univ fun j _ => (hv j).mul_left _).add_left _

theorem abs_quadForm_le_of_entry {G : Fin n → Fin n → ℝ} {E : Fin n → Fin n → ℚ} {h : ℚ}
    (hE : ∀ a b, |G a b| ≤ (E a b : ℝ)) (hsum : ∀ a, ∑ b, (E a b + E b a) ≤ 2 * h)
    (w : Fin n → ℝ) : |∑ a, ∑ b, G a b * (w a * w b)| ≤ (h : ℝ) * sqSum w := by
  refine abs_quadForm_le G (fun a => ?_) w
  have h' := (Rat.cast_le (K := ℝ)).2 (hsum a)
  push_cast at h'
  exact (sum_le_sum fun b _ => add_le_add (hE a b) (hE b a)).trans h'

theorem abs_sub_pi_mul_le (δ t : ℝ) :
    |δ - π * t| ≤ max |δ - (piLower : ℝ) * t| |δ - (piUpper : ℝ) * t| := by
  obtain ⟨hl, hu⟩ := GridTable.between_pi
  obtain ⟨h1, h2⟩ := GridTable.le_mul_of_mem (c := -t) hl hu
  obtain ⟨a1, a2⟩ := abs_le.1 (le_max_left |δ - (piLower : ℝ) * t| |δ - (piUpper : ℝ) * t|)
  obtain ⟨b1, b2⟩ := abs_le.1 (le_max_right |δ - (piLower : ℝ) * t| |δ - (piUpper : ℝ) * t|)
  rw [abs_le]
  rcases min_choice ((piLower : ℝ) * -t) ((piUpper : ℝ) * -t) with e | e <;>
    rcases max_choice ((piLower : ℝ) * -t) ((piUpper : ℝ) * -t) with f | f <;>
      rw [e] at h1 <;> rw [f] at h2 <;> constructor <;> linarith

theorem dir_mul_comm (j : Fin D.numTerms) (a b : Fin n) :
    RatPair.mul (C.dir P j a) (C.dir P j b) = RatPair.mul (C.dir P j b) (C.dir P j a) := by
  simp only [RatPair.mul, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

theorem hessCentre_comm (a b : Fin n) : C.hessCentre P a b = C.hessCentre P b a := by
  simp only [hessCentre, hessCoeff, hessPhase, dir_mul_comm (a := a) (b := b)]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [add_comm (D.quad l i)]
  split_ifs
  · rfl
  · simp only [RatPair.mul, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩

/-- The bounds of the entries are symmetric, so a bound of the row sums bounds the rows and
columns together. -/
theorem row_add_column_le {E : Fin n → Fin n → ℚ} {H : ℚ} (hE : ∀ a b, E a b = E b a)
    (h : ∀ a, ∑ b, E a b ≤ H) (a : Fin n) : ∑ b, (E a b + E b a) ≤ 2 * H := by
  simp only [Finset.sum_add_distrib, ← hE a]
  linarith [h a]

theorem re_two_pi_I_mul_sum (G : Fin n → Fin n → ℂ) (w : Fin n → ℝ) :
    (2 * π * Complex.I * ∑ a, ∑ b, G a b * ((w a * w b : ℝ) : ℂ)).re =
        ∑ a, ∑ b, -(2 * π * (G a b).im) * (w a * w b) ∧
      (2 * π * Complex.I * ∑ a, ∑ b, G a b * ((w a * w b : ℝ) : ℂ)).im =
        ∑ a, ∑ b, 2 * π * (G a b).re * (w a * w b) := by
  constructor <;>
    simp [Complex.re_sum, Complex.im_sum, mul_sum, mul_assoc]

theorem hessRe_entry_le (hv : ∀ j, Near (saddleValue S u j) (C.value j) (C.error j))
    (a b : Fin n) :
    |(if a = b then 1 else 0) - 2 * π * (C.hessExact u P S a b).im| ≤
      (C.hessReEntry P a b : ℝ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (near_hessExact hv a b (P := P)).abs_im_sub_le
  set δ : ℝ := if a = b then 1 else 0
  set c : ℝ := (((C.hessCentre P a b).2 : ℚ) : ℝ)
  set x := (C.hessExact u P S a b).im
  have e : (C.hessReEntry P a b : ℝ) = max |δ - (piLower : ℝ) * (2 * c)|
      |δ - (piUpper : ℝ) * (2 * c)| + 2 * piUpper * C.hessRad P a b := by
    simp only [hessReEntry, δ, c]
    split_ifs <;> push_cast <;> rfl
  have hr : (0 : ℝ) ≤ C.hessRad P a b := by linarith
  have hd : |δ - 2 * π * x - (δ - π * (2 * c))| ≤ 2 * piUpper * C.hessRad P a b := by
    rw [show δ - 2 * π * x - (δ - π * (2 * c)) = 2 * π * (c - x) by ring, abs_mul,
      abs_of_pos Real.two_pi_pos]
    exact mul_le_mul (by linarith [GridTable.between_pi.2]) (abs_le.2 ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by linarith [GridTable.between_pi.2, Real.pi_pos])
  have := abs_sub_abs_le_abs_sub (δ - 2 * π * x) (δ - π * (2 * c))
  rw [e]
  linarith [abs_sub_pi_mul_le δ (2 * c)]

/-- A bound of a number near a rational, times a number at most `K`. -/
theorem mul_abs_le {k : ℝ} {K c r : ℚ} {x : ℝ} (hk : |k| ≤ (K : ℝ)) (h : |x - c| ≤ r) :
    |k * x| ≤ ((K * (|c| + r) : ℚ) : ℝ) := by
  rw [abs_mul]
  push_cast
  exact mul_le_mul hk (by linarith [abs_sub_abs_le_abs_sub x c]) (abs_nonneg _)
    ((abs_nonneg _).trans hk)

theorem abs_two_pi_le : |2 * π| ≤ ((2 * piUpper : ℚ) : ℝ) := by
  rw [abs_of_pos Real.two_pi_pos]
  push_cast
  linarith [GridTable.between_pi.2]

theorem abs_pi_sq_le : |π ^ 2| ≤ ((piUpper ^ 2 : ℚ) : ℝ) := by
  rw [abs_of_nonneg (sq_nonneg π)]
  push_cast
  exact pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 2

theorem cubic_le (hv : ∀ j, Near (saddleValue S u j) (C.value j) (C.error j))
    (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hs : ∀ a b c, C.cubic a b c = C.cubic b a c ∧ C.cubic a b c = C.cubic a c b)
    (h : ∀ a b c, a ≤ b → b ≤ c → C.cubicTest P a b c = true) :
    ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
      cubicTensor D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) x y z *
        cubicTensor D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) x' y' z' *
        gaussianWeight [x, y, z, x', y', z'] ≤
      ((piUpper ^ 4 * (|C.cubicMoment| : ℤ) / 2 ^ 40 : ℚ) : ℝ) := by
  set t := fun a b c => (∑ j, RatPair.value (C.cubicPair P j a b c) *
    (saddleValue S u j * (1 + saddleValue S u j))).im * 2 ^ 20 with ht
  have hsymm : ∀ a b c, t a b c = t b a c ∧ t a b c = t a c b := fun a b c => by
    constructor <;>
      refine congrArg (fun z : ℂ => z.im * 2 ^ 20) (sum_congr rfl fun j _ => ?_) <;>
      simp only [cubicPair, value_mul] <;> ring
  have hT : ∀ a b c, |t a b c - C.cubic a b c| ≤ (C.cubicErr : ℝ) := by
    refine forall_of_sorted (fun a b c h' => ?_) (fun a b c h' => ?_) fun a b c hab hbc => ?_
    · rwa [← (hsymm a b c).1, ← (hs a b c).1]
    · rwa [← (hsymm a b c).2, ← (hs a b c).2]
    have hd := of_decide_eq_true (h a b c hab hbc)
    have hq := (Rat.cast_le (K := ℝ)).2 hd
    have hn := (near_sum univ fun j _ =>
      ((hv j).mul_one_add.mul_left (C.cubicPair P j a b c))).abs_im_sub_le
    set r := (∑ j, RatPair.mul (C.cubicPair P j a b c) (C.valueSq j)).2 with hr
    rw [Rat.cast_add, Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_intCast, show (((2 : ℚ) ^ 20 : ℚ) : ℝ) = (2 : ℝ) ^ 20 by norm_num] at hq
    have e : t a b c - C.cubic a b c = ((∑ j, RatPair.value (C.cubicPair P j a b c) *
        (saddleValue S u j * (1 + saddleValue S u j))).im - (r : ℝ)) * 2 ^ 20 +
        ((r : ℝ) * 2 ^ 20 - C.cubic a b c) := by simp only [ht]; ring
    rw [e]
    refine (abs_add_le _ _).trans (le_trans ?_ hq)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 20 by positivity), add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity))
  have hterm : ∀ (a b c a' b' c' : Fin n),
      cubicTensor D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c *
        cubicTensor D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a' b' c' *
          gaussianWeight [a, b, c, a', b', c'] ≤
      π ^ 4 / 2 ^ 40 * (((C.cubic a b c * C.cubic a' b' c' +
        (|C.cubic a b c| + |C.cubic a' b' c'|) * C.cubicErr + (C.cubicErr : ℤ) ^ 2) *
          gaussianWeight [a, b, c, a', b', c'] : ℤ) : ℝ) := fun a b c a' b' c' => by
    rw [cubicTensor_eq hu hS, cubicTensor_eq hu hS]
    have hprod : t a b c * t a' b' c' ≤ (C.cubic a b c : ℝ) * C.cubic a' b' c' +
        (|(C.cubic a b c : ℝ)| + |(C.cubic a' b' c' : ℝ)|) * C.cubicErr +
          (C.cubicErr : ℝ) ^ 2 := by
      set x := t a b c - C.cubic a b c with hx
      set y := t a' b' c' - C.cubic a' b' c' with hy
      have m : ∀ {p e : ℝ} {q : ℝ}, |e| ≤ q → p * e ≤ |p| * q := fun {p e q} he =>
        (le_abs_self _).trans ((abs_mul p e).trans_le
          (mul_le_mul_of_nonneg_left he (abs_nonneg p)))
      have m1 := m (p := (C.cubic a b c : ℝ)) (hT a' b' c')
      have m2 := m (p := (C.cubic a' b' c' : ℝ)) (hT a b c)
      have m3 := (le_abs_self _).trans ((abs_mul x y).trans_le
        (mul_le_mul (hT a b c) (hT a' b' c') (abs_nonneg _) (Nat.cast_nonneg _)))
      rw [show t a b c = C.cubic a b c + x by rw [hx]; ring,
        show t a' b' c' = C.cubic a' b' c' + y by rw [hy]; ring]
      linarith
    rw [Int.cast_mul, Int.cast_natCast, ← mul_assoc (π ^ 4 / 2 ^ 40)]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)
    push_cast
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hprod (by positivity))
    simp only [ht]
    ring
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ => sum_le_sum fun a' _ =>
    sum_le_sum fun b' _ => sum_le_sum fun c' _ => hterm a b c a' b' c').trans ?_
  simp only [← mul_sum, ← Int.cast_sum]
  have hsum : ∑ x, ∑ y, ∑ z, ∑ x', ∑ y', ∑ z',
      (C.cubic x y z * C.cubic x' y' z' + (|C.cubic x y z| + |C.cubic x' y' z'|) * C.cubicErr +
        (C.cubicErr : ℤ) ^ 2) * gaussianWeight [x, y, z, x', y', z'] = C.cubicMoment := by
    have ha : ∀ a b c, |C.cubic a b c| = |C.cubic b a c| ∧ |C.cubic a b c| = |C.cubic a c b| :=
      fun a b c => ⟨by rw [(hs a b c).1], by rw [(hs a b c).2]⟩
    have h1 : ∀ a b c : Fin n, (1 : ℤ) = 1 ∧ (1 : ℤ) = 1 := fun _ _ _ => ⟨rfl, rfl⟩
    simp only [cubicMoment, pairing]
    rw [← sum_gaussianWeight_six _ _ hs hs, ← sum_gaussianWeight_six _ _ ha h1,
      ← sum_gaussianWeight_six _ _ h1 ha, ← sum_gaussianWeight_six _ _ h1 h1]
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun x' _ => sum_congr rfl fun y' _ => sum_congr rfl fun z' _ => ?_
    ring
  rw [hsum,
    show π ^ 4 / 2 ^ 40 * ((C.cubicMoment : ℤ) : ℝ) = π ^ 4 * C.cubicMoment / 2 ^ 40 by ring]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (le_abs_self (C.cubicMoment : ℝ))
    (by positivity : (0 : ℝ) ≤ π ^ 4)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 4) (abs_nonneg _)

theorem centre_mem (hu : S.root.IsRoot u) (hS : S.check D = true) (j : Fin D.numTerms) :
    (centreLeft S j : ℝ) ≤ ((D.term j).arg (S.point u)).re ∧
      ((D.term j).arg (S.point u)).re ≤ (centreRight S j : ℝ) := by
  obtain ⟨h1, h2⟩ := SaddleData.re_arg_mem hu hS j
  simp only [centreLeft, centreRight]
  push_cast
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨h1, h2⟩

theorem le_sin_range (hu : S.root.IsRoot u) (hS : S.check D = true) {j : Fin D.numTerms} {r : ℚ}
    (h : C.rangeTest S j r = true) (hr : 0 ≤ r) :
    0 < ((D.term j).arg (S.point u)).re - (r + |((D.term j).shift).re| / C.level) ∧
      ((D.term j).arg (S.point u)).re + (r + |((D.term j).shift).re| / C.level) < 1 ∧
      (C.sinRange S j r : ℝ) ≤
        Real.sin (π * (((D.term j).arg (S.point u)).re - (r + |((D.term j).shift).re| / C.level))) ∧
      (C.sinRange S j r : ℝ) ≤
        Real.sin (π * (((D.term j).arg (S.point u)).re +
          (r + |((D.term j).shift).re| / C.level))) := by
  obtain ⟨hl, hh, -⟩ := of_decide_eq_true h
  obtain ⟨c1, c2⟩ := centre_mem hu hS j
  set l := centreLeft S j - (r + |shiftRat D j| / C.level) with hldef
  set m := centreRight S j + (r + |shiftRat D j| / C.level) with hmdef
  set a := ((D.term j).arg (S.point u)).re - (r + |((D.term j).shift).re| / C.level) with hadef
  set b := ((D.term j).arg (S.point u)).re + (r + |((D.term j).shift).re| / C.level) with hbdef
  have hlR : (l : ℝ) ≤ a := by
    rw [hldef, hadef, shift_re_eq]; push_cast; linarith
  have hmR : b ≤ (m : ℝ) := by
    rw [hmdef, hbdef, shift_re_eq]; push_cast; linarith
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hh' : (m : ℝ) < 1 := by exact_mod_cast hh
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : 0 ≤ |((D.term j).shift).re| / (C.level : ℝ) := by positivity
  have hab : a ≤ b := by rw [hadef, hbdef]; linarith
  have hl1 : l ≤ 1 := by
    have : (l : ℝ) ≤ ((1 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hm0 : 0 ≤ m := by
    have : ((0 : ℚ) : ℝ) ≤ (m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have sl : (C.sinRange S j r : ℝ) ≤ Real.sin (π * l) :=
    (Rat.cast_le.2 (min_le_left _ _)).trans (sinPiLower_le hl.le hl1)
  have sm : (C.sinRange S j r : ℝ) ≤ Real.sin (π * m) :=
    (Rat.cast_le.2 (min_le_right _ _)).trans (sinPiLower_le hm0 hh.le)
  exact ⟨hl'.trans_le hlR, hmR.trans_lt hh',
    le_sin_pi_of_mem hl'.le hh'.le sl sm ⟨hlR, hab.trans hmR⟩,
    le_sin_pi_of_mem hl'.le hh'.le sl sm ⟨hlR.trans hab, hmR⟩⟩

/-- The facts that the test of an argument gives. -/
theorem termTest_spec {j : Fin D.numTerms} (h : C.termTest S P j = true) :
    C.valueTest S j = true ∧ C.rangeTest S j (C.halfRe j) = true ∧
      C.rangeTest S j (C.slab j) = true ∧ 0 ≤ C.halfRe j ∧
      C.sqRe P j * C.radiusSq ≤ C.halfRe j ^ 2 ∧ 0 ≤ C.halfIm j ∧
      (∑ a, (C.dir P j a).2 ^ 2) * C.radiusSq ≤ C.halfIm j ^ 2 ∧ 0 < C.slab j ∧
      0 < sinCentre S j ∧ 0 < C.slabModulus j ∧
      C.slabModulus j ^ 2 ≤ C.sinRange S j (C.slab j) ^ 2 + C.height P j ^ 2 ∧
      0 < C.shareQuartic j ∧
      105 * C.quarticSqUpper S P j ^ 2 ≤ (C.rate ^ 2 * C.level * C.shareQuartic j) ^ 2 ∧
      0 < C.shareLength j ∧
      C.cubicUpper S j ^ 2 * C.sq P j ≤ C.rate * C.level * C.shareLength j ^ 2 := by
  simp only [termTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem height_nonneg (j : Fin D.numTerms) : (0 : ℝ) ≤ (C.height P j : ℝ) :=
  Rat.cast_nonneg.2 (mul_nonneg (by norm_num [piLower]) (le_max_left _ _))

theorem sinRange_pos {j : Fin D.numTerms} {r : ℚ} (h : C.rangeTest S j r = true) :
    (0 : ℝ) < (C.sinRange S j r : ℝ) := Rat.cast_pos.2 (of_decide_eq_true h).2.2

theorem derivBound_le {j : Fin D.numTerms} (h : C.termTest S P j = true) :
    (C.termBound S P j).derivBound ≤ (C.derivUpper S P j : ℝ) := by
  obtain ⟨-, h2, -⟩ := termTest_spec h
  simp only [CoreTerm.derivBound, termBound, derivUpper]
  push_cast
  refine div_le_div_of_nonneg_right (mul_le_mul GridTable.between_pi.2 ?_ (Real.exp_pos _).le
    (Real.pi_pos.le.trans GridTable.between_pi.2)) (sinRange_pos h2).le
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_expUpper _)
  have := abs_sub_pi_mul_le (0 : ℝ) (C.lowest P j)
  obtain ⟨hl, hu⟩ := GridTable.between_pi
  push_cast
  rcases le_total (0 : ℝ) (C.lowest P j) with hs | hs
  · exact le_max_of_le_left (by simpa using neg_le_neg (mul_le_mul_of_nonneg_right hl hs))
  · exact le_max_of_le_right (by simpa using neg_le_neg (mul_le_mul_of_nonpos_right hu hs))

theorem quarticBound_le {j : Fin D.numTerms} (h : C.termTest S P j = true) :
    (C.termBound S P j).quarticBound ≤ (C.quarticUpper S P j : ℝ) := by
  obtain ⟨-, -, h3, -, -, -, -, -, hc, hm, hm2, -⟩ := termTest_spec h
  have hc' : (0 : ℝ) < (sinCentre S j : ℝ) := Rat.cast_pos.2 hc
  have hs := sinRange_pos h3
  have hh := height_nonneg (C := C) (P := P) j
  have hm' : (0 : ℝ) < (C.slabModulus j : ℝ) := Rat.cast_pos.2 hm
  have hm2' := (Rat.cast_le (K := ℝ)).2 hm2
  push_cast at hm2'
  simp only [CoreTerm.quarticBound, termBound, quarticUpper]
  push_cast
  refine mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 3) (by norm_num))
    (min_le_min le_rfl ?_) (le_min (by positivity) (by positivity))
    (div_nonneg (pow_nonneg (Real.pi_pos.le.trans GridTable.between_pi.2) 3) (by norm_num))
  refine div_le_div₀ (by positivity) ?_ (pow_pos hm' 3)
    (pow_le_pow_left₀ hm'.le (Real.le_sqrt_of_sq_le hm2') 3)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg ((C.height P j : ℝ) ^ 2)]⟩

theorem quarticCoeff_mul_sq_le {j : Fin D.numTerms} (h : C.termTest S P j = true) :
    quarticCoeff D (C.termBound S P) j * (C.termBound S P j).sq ^ 2 ≤
      (C.quarticSqUpper S P j : ℝ) := by
  simp only [quarticCoeff, quarticSqUpper, termBound]
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (quarticBound_le h) (abs_nonneg _)) (by norm_num)) (sq_nonneg _)

theorem sum_norm_dir_sq (j : Fin D.numTerms) :
    ∑ a, ‖planeDir D (planeMatrix P.slantMatrix C.basisMatrix) j a‖ ^ 2 = (C.sq P j : ℝ) := by
  simp [planeDir_eq, Complex.sq_norm, Complex.normSq_apply, RatPair.value, CoreCertificate.sq,
    ← pow_two]

theorem decayLoss_le (h : ∀ j, C.termTest S P j = true) :
    decayLoss D (C.termBound S P) C.level ≤ (C.decayUpper S P : ℝ) := by
  simp only [decayLoss, decayUpper, termBound, shift_re_eq]
  push_cast
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 2) ?_)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
  · obtain ⟨-, h2, -⟩ := termTest_spec (h j)
    have := sinRange_pos h2
    rw [den]; push_cast; positivity
  · rw [← sum_norm_dir_sq]; positivity

theorem slabConst_le (h : ∀ j, C.termTest S P j = true) :
    slabConst D (C.termBound S P) C.level ≤ (C.slabUpper S P : ℝ) := by
  simp only [slabConst, slabUpper, shift_re_eq]
  push_cast
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (derivBound_le (h j)) (by positivity)) ?_) (abs_nonneg _)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (quarticBound_le (h j)) (by norm_num)) (Even.pow_nonneg ⟨2, rfl⟩ _)) (by positivity)

theorem ballConst_le (h : ∀ j, C.termTest S P j = true) :
    ballConst D (C.termBound S P) C.level ≤ (C.ballUpper S P : ℝ) := by
  simp only [ballConst, ballUpper, shift_re_eq]
  push_cast
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (derivBound_le (h j)) (abs_nonneg _)) (by positivity))
    (Nat.cast_nonneg _)

theorem cubicCoeff_le {j : Fin D.numTerms} (h : C.termTest S P j = true) :
    cubicCoeff D (C.termBound S P) C.level j ≤ (C.cubicUpper S j : ℝ) := by
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := termTest_spec h
  have hc' : (0 : ℝ) < (sinCentre S j : ℝ) := Rat.cast_pos.2 hc
  simp only [cubicCoeff, cubicUpper, termBound, shift_re_eq]
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le GridTable.between_pi.2 2) (by positivity))
    (by positivity)) (Nat.cast_nonneg _)

theorem sum_sq_le {x : Fin n → ℝ} {c : Fin n → ℚ × ℚ} (f : ℚ × ℚ → ℚ) {r : Fin n → ℚ}
    (h : ∀ a, |x a - f (c a)| ≤ r a) :
    sqSum (fun a => 2 * π * x a) ≤
      ((4 * piUpper ^ 2 * ∑ a, (|f (c a)| + r a) ^ 2 : ℚ) : ℝ) := by
  rw [sqSum, show (4 * piUpper ^ 2 * ∑ a, (|f (c a)| + r a) ^ 2 : ℚ) =
    ∑ a, (2 * piUpper * (|f (c a)| + r a)) ^ 2 by rw [mul_sum]; congr 1; funext a; ring,
    Rat.cast_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Rat.cast_pow, ← sq_abs (2 * π * x a)]
  exact pow_le_pow_left₀ (abs_nonneg _) (mul_abs_le abs_two_pi_le (h a)) 2

/-- **The numbers of a checked certificate are valid.** -/
theorem holds (hu : S.root.IsRoot u) (hS : S.check D = true) (h : C.check S P = true) :
    (C.toBudget S P).Holds (S.point u) (planeMatrix P.slantMatrix C.basisMatrix)
      (C.level : ℝ) := by
  simp only [check, formTest, shareTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hIm, hterm⟩, ⟨hrows, hsym⟩, hcub⟩,
    ⟨⟨hR, hrate, hlev, hHR0, hHI0, hQR0, hQI0, hdecay⟩,
      hL0, hL, hC0, hC, hE0, hE, hQ0, hQ⟩, ht, ht1, htb, htb1, -⟩ := h
  have hv : ∀ j, Near (saddleValue S u j) (C.value j) (C.error j) := fun j =>
    near_saddleValue hu hS (termTest_spec (hterm j)).1
  have hHR := row_add_column_le (E := C.hessReEntry P) (fun a b => by
    simp only [hessReEntry, hessCentre_comm (a := a) (b := b), hessRad, hessCoeff,
      dir_mul_comm (a := a) (b := b), eq_comm (a := a) (b := b)]) fun a => (hrows a).1
  have hHI := row_add_column_le (E := C.hessImEntry P) (fun a b => by
    simp only [hessImEntry, hessCentre_comm (a := a) (b := b), hessRad, hessCoeff,
      dir_mul_comm (a := a) (b := b)]) fun a => (hrows a).2.1
  have hQR := row_add_column_le (E := C.extraReEntry P) (fun a b => by
    simp only [extraReEntry, extraCentre, extraRad, extraCoeff,
      dir_mul_comm (a := a) (b := b)]) fun a => (hrows a).2.2.1
  have hQI := row_add_column_le (E := C.extraImEntry P) (fun a b => by
    simp only [extraImEntry, extraCentre, extraRad, extraCoeff,
      dir_mul_comm (a := a) (b := b)]) fun a => (hrows a).2.2.2
  have hbox : P.saddleIm.Mem (2 ^ 20) fun k => (S.point u k).im := fun k => by
    obtain ⟨a, b⟩ := SaddleData.im_point_mem hu (hIm k)
    rw [div_le_iff₀ (by positivity)] at a
    rw [le_div_iff₀ (by positivity)] at b
    exact ⟨a, b⟩
  have him : ∀ j, (C.lowest P j : ℝ) + C.halfIm j ≤ ((D.term j).arg (S.point u)).im ∧
      ((D.term j).arg (S.point u)).im ≤ (C.highest P j : ℝ) - C.halfIm j := fun j => by
    obtain ⟨a, b⟩ := linearForm_mem (c := (D.term j).coeff) hbox
    have e : ∑ i, ((D.term j).coeff i : ℝ) * ((S.point u i).im * 2 ^ 20) =
        ((D.term j).arg (S.point u)).im * 2 ^ 20 := by
      simp [DilogTerm.arg, Finset.sum_mul, mul_assoc]
    rw [e] at a b
    simp only [lowest, highest]
    push_cast
    constructor <;> ring_nf at a b ⊢ <;> linarith
  have hlin : ∀ a, linearVec D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a =
      2 * π * Complex.I * C.linExact u P S a := linearVec_eq hu hS
  have hterms : ∀ j, (C.termBound S P j).Holds D (S.point u)
      (planeMatrix P.slantMatrix C.basisMatrix) C.level C.radiusSq j := fun j => by
    obtain ⟨-, h2, h3, hre, hre2, him0, him2, hslab, hcen, -⟩ := termTest_spec (hterm j)
    obtain ⟨b1, b2, b3, b4⟩ := le_sin_range hu hS h2 hre
    obtain ⟨s1, s2, s3, s4⟩ := le_sin_range hu hS h3 hslab.le
    obtain ⟨i1, i2⟩ := him j
    obtain ⟨c1, c2⟩ := centre_mem hu hS j
    have hs2 := sinRange_pos h2
    have hheight : ∀ v ∈ Set.Icc (((D.term j).arg (S.point u)).im - C.halfIm j)
        (((D.term j).arg (S.point u)).im + C.halfIm j),
        (C.height P j : ℝ) ≤ |Real.sinh (π * v)| := fun v hv => by
      rw [Real.abs_sinh]
      refine le_trans ?_ (Real.self_le_sinh_iff.2 (abs_nonneg _))
      rw [abs_mul, abs_of_pos Real.pi_pos, height]
      push_cast
      exact mul_le_mul GridTable.between_pi.1 (max_le (abs_nonneg _) (max_le
        (le_trans (by linarith [hv.1]) (le_abs_self v))
        (le_trans (by linarith [hv.2]) (neg_le_abs v)))) (le_max_left _ _) Real.pi_pos.le
    exact {
      sq_le := (sum_norm_dir_sq j).le
      sqRe_le := le_of_eq (by simp [planeDir_eq, termBound, sqRe, RatPair.value])
      re_nonneg := Rat.cast_nonneg.2 hre
      re_le := by simpa [termBound] using (Rat.cast_le (K := ℝ)).2 hre2
      im_nonneg := Rat.cast_nonneg.2 him0
      im_le := by simpa [planeDir_eq, termBound, RatPair.value] using (Rat.cast_le (K := ℝ)).2 him2
      sinBall_pos := hs2
      ball_left := b1
      ball_right := b2
      sinBall_left := b3
      sinBall_right := b4
      low_le := by
        simp only [termBound]
        linarith
      den_pos := by
        simp only [termBound, den]
        push_cast
        positivity
      den_le := fun v hv => by
        simp only [termBound, den]
        push_cast
        rw [add_le_add_iff_left, ← sq_abs (Real.sinh _)]
        exact pow_le_pow_left₀ (height_nonneg j) (hheight v hv) 2
      height_nonneg := height_nonneg j
      height_le := hheight
      sinCentre_pos := Rat.cast_pos.2 hcen
      sinCentre_le := by
        obtain ⟨hl, hh, -⟩ := of_decide_eq_true h2
        have hq : 0 ≤ C.halfRe j + |shiftRat D j| / C.level := by positivity
        have h01 : (centreLeft S j : ℝ) ≤ centreRight S j := c1.trans c2
        have h01' : centreLeft S j ≤ centreRight S j := by exact_mod_cast h01
        exact le_sin_pi_of_mem (Rat.cast_nonneg.2 (by linarith : (0 : ℚ) ≤ centreLeft S j))
          (by exact_mod_cast (by linarith : centreRight S j ≤ 1))
          ((Rat.cast_le.2 (min_le_left _ _)).trans (sinPiLower_le (by linarith) (by linarith)))
          ((Rat.cast_le.2 (min_le_right _ _)).trans (sinPiLower_le (by linarith) (by linarith)))
          ⟨c1, c2⟩
      slab_pos := Rat.cast_pos.2 hslab
      slab_left := s1
      slab_right := s2
      sinSlab_pos := sinRange_pos h3
      sinSlab_left := s3
      sinSlab_right := s4 }
  have hN : (0 : ℝ) < (C.level : ℝ) := Nat.cast_pos.2 hlev
  have hrate' : (0 : ℝ) < (C.rate : ℝ) := Rat.cast_pos.2 hrate
  refine
    { term := hterms
      radiusSq_nonneg := Rat.cast_nonneg.2 hR
      rate_pos := hrate'
      rate_le := ?_
      hessRe_nonneg := Rat.cast_nonneg.2 hHR0
      hessIm_nonneg := Rat.cast_nonneg.2 hHI0
      hessRe_le := fun w => ?_
      hessIm_le := fun w => ?_
      quadRe_nonneg := Rat.cast_nonneg.2 hQR0
      quadIm_nonneg := Rat.cast_nonneg.2 hQI0
      quadRe_le := fun w => ?_
      quadIm_le := fun w => ?_
      shareLinear_pos := Rat.cast_pos.2 hL0
      shareLinear_le := ?_
      shareCubic_pos := Rat.cast_pos.2 hC0
      shareCubic_le := ?_
      shareConst_pos := Rat.cast_pos.2 hE0
      shareConst_le := (slabConst_le hterm).trans (Rat.cast_le.2 hE)
      shareQuad_pos := Rat.cast_pos.2 hQ0
      shareQuad_le := ?_
      shareQuartic_pos := fun j => ?_
      shareQuartic_le := fun j => ?_
      shareLength_pos := fun j => ?_
      shareLength_le := fun j => ?_
      tail_pos := Rat.cast_pos.2 ht
      tail_le := by simpa [toBudget] using (Rat.cast_le (K := ℝ)).2 ht1
      tailBound_pos := Rat.cast_pos.2 htb
      tailBound_le := by simpa [toBudget] using (Rat.cast_le (K := ℝ)).2 htb1 }
  · have h1 : sqSum (fun a => (linearVec D (S.point u)
        (planeMatrix P.slantMatrix C.basisMatrix) a).re) ≤ (C.linReSq P : ℝ) := by
      have := sum_sq_le (x := fun a => -(C.linExact u P S a).im)
        (c := fun a => ((C.linCentre P a).1, -(C.linCentre P a).2)) Prod.snd
        (r := C.linRad P) fun a => by
          simpa [abs_sub_comm, neg_add_eq_sub] using (near_linExact hv a).abs_im_sub_le
      simp only [abs_neg] at this
      simpa [hlin, linReSq] using this
    have hd := (Rat.cast_le (K := ℝ)).2 hdecay
    push_cast at hd
    have := div_le_div_of_nonneg_right h1 hN.le
    simp only [toBudget]
    linarith [decayLoss_le hterm]
  · simp only [toBudget]
    rw [lineDeriv2_eq hu hS, (re_two_pi_I_mul_sum _ w).1]
    have e : sqSum w = ∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * (w a * w b) := by
      simp [sqSum, pow_two]
    refine le_of_eq_of_le (congrArg abs ?_) (abs_quadForm_le_of_entry (hessRe_entry_le hv) hHR w)
    rw [e, ← sum_add_distrib]
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp only [toBudget]
    rw [lineDeriv2_eq hu hS, (re_two_pi_I_mul_sum _ w).2]
    exact abs_quadForm_le_of_entry (fun a b => mul_abs_le abs_two_pi_le
      (near_hessExact hv a b).abs_re_sub_le) hHI w
  · simp only [toBudget]
    rw [quadExtra_eq hu hS, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    simp only [Complex.re_sum, Complex.re_mul_ofReal, mul_sum, ← mul_assoc (π ^ 2)]
    exact abs_quadForm_le_of_entry (fun a b => mul_abs_le abs_pi_sq_le
      (near_extraExact hv a b).abs_re_sub_le) hQR w
  · simp only [toBudget]
    rw [quadExtra_eq hu hS, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    simp only [Complex.im_sum, Complex.im_mul_ofReal, mul_sum, ← mul_assoc (π ^ 2)]
    exact abs_quadForm_le_of_entry (fun a b => mul_abs_le abs_pi_sq_le
      (near_extraExact hv a b).abs_im_sub_le) hQI w
  · have h1 := sum_sq_le (x := fun a => (C.linExact u P S a).re) (c := C.linCentre P) Prod.fst
      (r := C.linRad P) fun a => (near_linExact hv a).abs_re_sub_le
    have hl := (Rat.cast_le (K := ℝ)).2 hL
    simp only [linImSq] at hl
    refine le_trans ?_ ((h1.trans hl).trans_eq ?_)
    · simp [hlin]
    · simp [toBudget]
  · refine (cubic_le hv hu hS hsym hcub).trans ((Rat.cast_le.2 hC).trans_eq ?_)
    simp [toBudget]
  · simpa [toBudget] using (Rat.cast_le (K := ℝ)).2 hQ
  · exact Rat.cast_pos.2 (termTest_spec (hterm j)).2.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hq, -⟩ := termTest_spec (hterm j)
    have h0 : 0 ≤ quarticCoeff D (C.termBound S P) j * (C.termBound S P j).sq ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (hterms j).quarticBound_nonneg)
        (by norm_num)) (sq_nonneg _)
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0
      (quarticCoeff_mul_sq_le (hterm j)) 2) (by norm_num)) ?_
    simpa [toBudget] using (Rat.cast_le (K := ℝ)).2 hq
  · exact Rat.cast_pos.2 (termTest_spec (hterm j)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hq⟩ := termTest_spec (hterm j)
    have h0 : 0 ≤ cubicCoeff D (C.termBound S P) C.level j := by
      unfold cubicCoeff
      positivity
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (cubicCoeff_le (hterm j)) 2)
      ((sum_nonneg fun a _ => sq_nonneg _).trans (hterms j).sq_le)) ?_
    simpa [toBudget, termBound] using (Rat.cast_le (K := ℝ)).2 hq

theorem tailShare_le {M s root : ℚ} {m : Fin D.numTerms → ℕ} (hM : 0 ≤ M) (hR : 0 ≤ C.radiusSq)
    (hs : 0 < s) (hs1 : s ≤ 1) (hroot : 0 ≤ root) (hroot' : 1 ≤ s * root ^ 2) :
    tailShare n (M : ℝ) C.radiusSq s (fun j => (C.termBound S P j).sqRe)
      (fun j => (C.termBound S P j).slab) m ≤ (C.tailUpper P M s root m : ℝ) := by
  have h := exp_neg_le_expNegUpper (x := (1 - s) * M / 2 * C.radiusSq)
    (mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.2 hs1) hM) zero_le_two) hR)
  simp only [tailShare, tailUpper, termBound]
  push_cast at h ⊢
  refine add_le_add (mul_le_mul (by simpa [neg_mul] using h)
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ n) (by positivity)
    (le_trans (Real.exp_pos _).le h)) le_rfl
  rw [Real.sqrt_le_iff]
  refine ⟨Rat.cast_nonneg.2 hroot, ?_⟩
  rw [div_le_iff₀ (Rat.cast_pos.2 hs)]
  have := (Rat.cast_le (K := ℝ)).2 hroot'
  push_cast at this
  linarith

/-- **The bound of the loss.** -/
theorem loss_le (hu : S.root.IsRoot u) (hS : S.check D = true) (h : C.check S P = true) :
    (C.toBudget S P).loss (C.level : ℝ) ≤ (C.lossUpper S P : ℝ) := by
  have hH := holds hu hS h
  simp only [check, shareTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨-, hterm⟩, -⟩, ⟨⟨hR, hrate, hlev, -⟩, -⟩,
    ht, ht1, htb, htb1, hr0, hr, hrt0, hrt, hrb0, hrb⟩ := h
  have hrate' : (0 : ℝ) < (C.rate : ℝ) := Rat.cast_pos.2 hrate
  have t1 := tailShare_le (C := C) (S := S) (P := P) (m := C.order) (M := (C.level : ℚ))
    (Nat.cast_nonneg _) hR ht ht1 hrt0 hrt
  have t2 := tailShare_le (C := C) (S := S) (P := P) (m := C.orderBound) (M := C.rate * C.level)
    (by positivity) hR htb htb1 hrb0 hrb
  have hq : ∑ j, quarticCoeff D (C.termBound S P) j * (C.termBound S P j).sq ^ 2 ≤
      ∑ j, (C.quarticSqUpper S P j : ℝ) := sum_le_sum fun j _ => quarticCoeff_mul_sq_le (hterm j)
  have hexp : Real.exp (ballConst D (C.termBound S P) C.level) ≤
      (expUpper (C.ballUpper S P) : ℝ) :=
    (Real.exp_le_exp.2 (ballConst_le hterm)).trans (exp_le_expUpper _)
  have hroot : Real.sqrt (1 / (C.rate : ℝ)) ^ n ≤ (C.rootRate : ℝ) ^ n := by
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ n
    rw [Real.sqrt_le_iff]
    refine ⟨Rat.cast_nonneg.2 hr0, ?_⟩
    rw [div_le_iff₀ hrate']
    have := (Rat.cast_le (K := ℝ)).2 hr
    push_cast at this
    linarith
  push_cast at t1 t2
  simp only [CoreBudget.loss, toBudget, lossUpper]
  push_cast
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (slabConst_le hterm) le_rfl)
    le_rfl) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num))
      (Nat.cast_nonneg _))) t1) ?_
  refine mul_le_mul (mul_le_mul hexp hroot (by positivity)
    ((Real.exp_pos _).le.trans hexp)) (add_le_add le_rfl t2) ?_
    (mul_nonneg ((Real.exp_pos _).le.trans hexp) (pow_nonneg (Rat.cast_nonneg.2 hr0) n))
  refine add_nonneg (by positivity) (add_nonneg (by positivity) (sum_nonneg fun j _ => ?_))
  refine mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg ?_ (by positivity)) _)
  exact (sum_nonneg fun a _ => sq_nonneg _).trans (hH.term j).sqRe_le

/-- The determinant of the basis over the reals. -/
theorem det_basisMatrix : C.basisMatrix.det = ((Matrix.of C.basis).det : ℝ) :=
  ((Rat.castHom ℝ).map_det (Matrix.of C.basis)).symm

/-- The constant of the core from a comparison of rational numbers. -/
theorem le_abs_det_mul (hu : S.root.IsRoot u) (hS : S.check D = true) (h : C.check S P = true)
    {K : ℚ} (hK : K ≤ |(Matrix.of C.basis).det| * (1 - C.lossUpper S P)) :
    (K : ℝ) ≤ |C.basisMatrix.det| * (1 - (C.toBudget S P).loss (C.level : ℝ)) := by
  have hK' := (Rat.cast_le (K := ℝ)).2 hK
  rw [Rat.cast_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_one] at hK'
  rw [det_basisMatrix]
  exact hK'.trans (mul_le_mul_of_nonneg_left (by linarith [loss_le hu hS h]) (abs_nonneg _))

end CoreCertificate

end VolumeConjecture.ModularityAux

end
