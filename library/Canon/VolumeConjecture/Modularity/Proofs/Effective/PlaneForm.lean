/-
The decay of the potential on the ball of a certified core.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogFifth
import Canon.VolumeConjecture.Modularity.Proofs.Effective.QuarticForm
import Canon.VolumeConjecture.Modularity.Proofs.Effective.PlaneTaylor
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds

/-!
# A test of the decay of the potential on the plane

A core certificate gives the Hessian form at the saddle and the boxes of the arguments over the
ball.  With an integer enclosure of the real cubic form, a bound of the real quartic form and, for
each argument, a bound of the remainder of fifth order from the fifth derivative of the dilogarithm
on sixteen steps from the saddle, the decay of the certificate on the ball is the positivity of one
integer quadratic form.

## Main definitions

* `VolumeConjecture.ModularityAux.PlaneForm`: the data; `PlaneForm.check`: the test.

## Main results

* `PlaneForm.potential_le`: the decay, as the core estimate on the plane asks for it.
-/

noncomputable section

open Finset Matrix VolumeConjecture.Expansion
open VolumeConjecture.Expansion.GridTable (piLower piUpper)
open VolumeConjecture.Expansion.DilogData (schurPos quad_nonneg_of_schurPos)
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- A symmetric rational matrix whose rounding down by `n` units of `2⁻⁴⁰` passes the test of
positivity gives a nonnegative form. -/
theorem quad_nonneg_of_schurPos_floor {n : ℕ} (E : Fin n → Fin n → ℚ) (hE : ∀ a b, E a b = E b a)
    (h : schurPos n (fun a b => ⌊E a b * 2 ^ 40⌋ - if a = b then (n : ℤ) else 0) = true)
    (w : Fin n → ℝ) : 0 ≤ ∑ a, ∑ b, (E a b : ℝ) * (w a * w b) := by
  have hpos := quad_nonneg_of_schurPos n _ h
    (fun a b => by simp only [hE a b, eq_comm (a := a) (b := b)]) w
  set δ := fun a b => (E a b : ℝ) * 2 ^ 40 - (⌊E a b * 2 ^ 40⌋ : ℤ) with hδ
  have hδ1 : ∀ a b, |δ a b| ≤ 1 := fun a b => by
    have h1 := (Rat.cast_le (K := ℝ)).2 (Int.floor_le (E a b * 2 ^ 40))
    have h2 := (Rat.cast_le (K := ℝ)).2 (Int.lt_floor_add_one (E a b * 2 ^ 40)).le
    push_cast at h1 h2
    rw [hδ, abs_le]
    constructor <;> linarith
  have herr := abs_quadForm_le δ (h := (n : ℝ)) (fun a => (sum_le_sum fun b _ =>
    add_le_add (hδ1 a b) (hδ1 b a)).trans_eq (by simp; ring)) w
  have e : ∑ a, ∑ b, (E a b : ℝ) * (w a * w b) * 2 ^ 40 =
      ∑ a, ∑ b, ((⌊E a b * 2 ^ 40⌋ - if a = b then (n : ℤ) else 0 : ℤ) : ℝ) * (w a * w b) +
        (n : ℝ) * sqSum w + ∑ a, ∑ b, δ a b * (w a * w b) := by
    have hn : (n : ℝ) * sqSum w =
        ∑ a, ∑ b, (if a = b then (n : ℝ) else 0) * (w a * w b) := by
      simp [sqSum, mul_sum, sq]
    rw [hn, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [hδ]
    split_ifs <;> push_cast <;> ring
  simp only [← sum_mul] at e
  nlinarith [(abs_le.1 herr).1]

/-- The data of the test: the share `ρ` of the cubic form, the cubic form in units of `π² / 2²⁰`
with its error, the bound of the quartic form and the bounds of the remainders, as multiples of the
fourth power of the argument. -/
structure PlaneForm (n m : ℕ) where
  /-- The share of the cubic form. -/
  share : ℚ
  /-- The real cubic form. -/
  cubic : Fin n → Fin n → Fin n → ℤ
  /-- Its error. -/
  cubicErr : ℕ
  /-- The bound of the quartic form. -/
  quartic : QuarticBound n
  /-- The bounds of the remainders of fifth order over the fourth powers. -/
  remainder : Fin m → ℚ

namespace PlaneForm

open RatPair

variable {n : ℕ} {D : DilogData n} (F : PlaneForm n D.numTerms) (C : CoreCertificate n D.numTerms)
  (S : SaddleData n) (P : PlaneData n)

/-- The test of one entry of the real cubic form. -/
def cubicTest (a b c : Fin n) : Bool :=
  decide (|(∑ j, RatPair.mul (C.cubicPair P j a b c) (C.valueSq j)).1 * 2 ^ 20 - F.cubic a b c| +
    (∑ j, absBound (C.cubicPair P j a b c) * C.errorSq j) * 2 ^ 20 ≤ (F.cubicErr : ℚ))

/-- A lower bound of the sine up to the share `t` of the range over the ball. -/
def stepSin (j : Fin D.numTerms) (t : ℚ) : ℚ :=
  min (sinPiLower (CoreCertificate.centreLeft S j - t * C.halfRe j))
    (sinPiLower (CoreCertificate.centreRight S j + t * C.halfRe j))

/-- A lower bound of `|sinh (π Im)|` up to the share `t` of the range over the ball. -/
def stepHeight (j : Fin D.numTerms) (t : ℚ) : ℚ :=
  piLower * max 0 (max ((lowerForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 - t * C.halfIm j)
    (-((upperForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 + t * C.halfIm j)))

/-- A bound of the fifth derivative, over `2π⁴`, up to the share `t` of the range over the ball. -/
def stepBound (j : Fin D.numTerms) (t : ℚ) : ℚ :=
  (3 - 2 * stepSin C S j t ^ 2 + 2 * stepHeight C P j t ^ 2) /
    (stepSin C S j t ^ 2 + stepHeight C P j t ^ 2) ^ 2

/-- The test that the range up to the share `t` lies in the unit interval. -/
def stepTest (j : Fin D.numTerms) (t : ℚ) : Bool :=
  decide (0 < CoreCertificate.centreLeft S j - t * C.halfRe j ∧
    CoreCertificate.centreRight S j + t * C.halfRe j < 1 ∧ 0 < stepSin C S j t)

/-! The shares tested are `T / 16`.  At such a share the bounds are quotients of integers, and the
test evaluates them in integers, as rational arithmetic costs the kernel a `gcd` at every step. -/

/-- The denominator of `sinPiLower (p / q)`. -/
def sinDen (q : ℤ) : ℤ := ((5040 * 10 ^ 140 : ℕ) : ℤ) * (q * q * q * (q * q * q) * q)

/-- The numerator of `sinPiLower (p / q)` over `sinDen q`. -/
def sinNum (p q : ℤ) : ℤ :=
  let u := min p (q - p)
  u * (((5040 * 314159265358979323846 * 10 ^ 120 : ℕ) : ℤ) * (q * q * q * (q * q * q)) -
    u * u * (((840 * 314159265358979323847 ^ 3 * 10 ^ 80 : ℕ) : ℤ) * (q * q * (q * q)) -
      u * u * (((42 * 314159265358979323846 ^ 5 * 10 ^ 40 : ℕ) : ℤ) * (q * q) -
        u * u * ((314159265358979323847 ^ 7 : ℕ) : ℤ))))

/-- The common denominator of the ends of a range. -/
def rangeUnit (j : Fin D.numTerms) : ℤ :=
  ((2 ^ (argPrecision + 1) : ℕ) : ℤ) * 16 * (C.halfRe j).den

/-- The numerator of the lower end of the range at the share `T / 16`. -/
def rangeLeft (j : Fin D.numTerms) (T : ℕ) : ℤ :=
  (S.strandInterval D j).1 * 16 * (C.halfRe j).den -
    T * (C.halfRe j).num * ((2 ^ (argPrecision + 1) : ℕ) : ℤ)

/-- The numerator of the upper end. -/
def rangeRight (j : Fin D.numTerms) (T : ℕ) : ℤ :=
  (S.strandInterval D j).2 * 16 * (C.halfRe j).den +
    T * (C.halfRe j).num * ((2 ^ (argPrecision + 1) : ℕ) : ℤ)

/-- The numerator of the bound of the sine. -/
def sinStep (j : Fin D.numTerms) (T : ℕ) : ℤ :=
  min (sinNum (rangeLeft C S j T) (rangeUnit C j)) (sinNum (rangeRight C S j T) (rangeUnit C j))

/-- The common denominator of the bounds of the height. -/
def heightUnit (j : Fin D.numTerms) : ℤ := ((10 ^ 20 * 2 ^ 24 : ℕ) : ℤ) * (C.halfIm j).den

/-- The numerator of the bound of the height. -/
def heightStep (j : Fin D.numTerms) (T : ℕ) : ℤ :=
  314159265358979323846 * max 0 (max
    (lowerForm (D.term j).coeff P.saddleIm * 16 * (C.halfIm j).den -
      T * (C.halfIm j).num * ((2 ^ 20 : ℕ) : ℤ))
    (-(upperForm (D.term j).coeff P.saddleIm * 16 * (C.halfIm j).den +
      T * (C.halfIm j).num * ((2 ^ 20 : ℕ) : ℤ))))

/-- The test of a range in integers. -/
def stepOk (j : Fin D.numTerms) (T : ℕ) : Bool :=
  decide (0 < rangeLeft C S j T ∧ rangeRight C S j T < rangeUnit C j ∧ 0 < sinStep C S j T)

/-- The bound at the share `T / 16` in units of `2⁻¹²`, rounded up. -/
def stepCeil (j : Fin D.numTerms) (T : ℕ) : ℤ :=
  let K := sinDen (rangeUnit C j)
  let L := heightUnit C j
  let W := sinStep C S j T * L * (sinStep C S j T * L)
  let V := heightStep C P j T * K * (heightStep C P j T * K)
  let Z := K * L * (K * L)
  (-(-(((2 ^ 12 : ℕ) : ℤ) * ((3 * Z - 2 * W + 2 * V) * Z)) / ((W + V) * (W + V))))

/-- An upper bound, in units of `2⁻¹² 16⁻⁵`, of the sum over the steps of the bounds of the fifth
derivative against their weights. -/
def stepSum (j : Fin D.numTerms) : ℤ :=
  ∑ i : Fin 16, stepCeil C S P j ((i : ℕ) + 1) *
    (((16 - (i : ℕ)) ^ 5 - (15 - (i : ℕ)) ^ 5 : ℕ) : ℤ)

/-- The test of the bound of one remainder. -/
def remainderTest (j : Fin D.numTerms) : Bool :=
  decide (∀ i : Fin 16, stepOk C S j ((i : ℕ) + 1) = true) &&
    decide (0 ≤ F.remainder j ∧
      (piUpper ^ 4 / 60 * ((stepSum C S P j : ℚ) / ((2 ^ 12 * 16 ^ 5 : ℕ) : ℚ))) ^ 2 *
        (C.sq P j * C.radiusSq) ≤ F.remainder j ^ 2)

/-- The factor of the squared cubic form in units of `2⁻⁴⁰`. -/
def cubicFactor : ℚ := C.radiusSq / F.share * piUpper ^ 4 / 2 ^ 40

/-- An entry of the form whose positivity is tested. -/
def entry (a b : Fin n) : ℚ :=
  (if a = b then 1 - C.hessRe - C.decay - F.share - 2 * C.radiusSq * F.quartic.upper -
      1025 * F.cubicFactor C * (n : ℚ) ^ 3 * (F.cubicErr : ℚ) ^ 2 else 0) -
    1025 / 1024 * F.cubicFactor C * ∑ x, ∑ y, ((F.cubic a x y * F.cubic b x y : ℤ) : ℚ) -
    2 * C.radiusSq * ∑ j, |((D.term j).sign : ℚ)| * F.remainder j * C.sq P j *
      ((C.dir P j a).1 * (C.dir P j b).1 + (C.dir P j a).2 * (C.dir P j b).2)

/-- The form in integers, rounded down in units of `2⁻⁴⁰`. -/
def intEntry (a b : Fin n) : ℤ := ⌊F.entry C P a b * 2 ^ 40⌋ - if a = b then (n : ℤ) else 0

/-- The test. -/
def check : Bool :=
  decide (0 < F.share) && decide (∀ j, F.remainderTest C S P j = true) &&
    decide (∀ a b c, (F.cubic a b c = F.cubic b a c ∧ F.cubic a b c = F.cubic a c b) ∧
      (a ≤ b → b ≤ c → F.cubicTest C P a b c = true)) && F.quartic.check C P &&
    schurPos n (F.intEntry C P)

theorem sinDen_pos {q : ℤ} (hq : 0 < q) : 0 < sinDen q := by
  unfold sinDen
  positivity

theorem sinPiLower_div {p q : ℤ} (hq : 0 < q) :
    sinPiLower ((p : ℚ) / q) = (sinNum p q : ℚ) / sinDen q := by
  have hq' : (0 : ℚ) < q := Int.cast_pos.2 hq
  have hu : min ((p : ℚ) / q) (1 - p / q) = ((min p (q - p) : ℤ) : ℚ) / q := by
    rw [one_sub_div hq'.ne', min_div_div_right hq'.le, Int.cast_min, Int.cast_sub]
  simp only [sinPiLower, hu, sinNum, sinDen, piLower, piUpper]
  set u := min p (q - p)
  push_cast
  field_simp
  ring

theorem rangeUnit_pos (j : Fin D.numTerms) : 0 < rangeUnit C j := by
  unfold rangeUnit
  have := (C.halfRe j).den_pos
  positivity

theorem centreLeft_sub (j : Fin D.numTerms) (T : ℕ) :
    CoreCertificate.centreLeft S j - (T : ℚ) / 16 * C.halfRe j =
      (rangeLeft C S j T : ℚ) / rangeUnit C j := by
  have h := Rat.num_div_den (C.halfRe j)
  conv_lhs => rw [← h]
  simp only [CoreCertificate.centreLeft, rangeLeft, rangeUnit]
  push_cast
  field_simp

theorem centreRight_add (j : Fin D.numTerms) (T : ℕ) :
    CoreCertificate.centreRight S j + (T : ℚ) / 16 * C.halfRe j =
      (rangeRight C S j T : ℚ) / rangeUnit C j := by
  have h := Rat.num_div_den (C.halfRe j)
  conv_lhs => rw [← h]
  simp only [CoreCertificate.centreRight, rangeRight, rangeUnit]
  push_cast
  field_simp

theorem stepSin_eq (j : Fin D.numTerms) (T : ℕ) :
    stepSin C S j ((T : ℚ) / 16) = (sinStep C S j T : ℚ) / sinDen (rangeUnit C j) := by
  have hd : (0 : ℚ) ≤ (sinDen (rangeUnit C j) : ℚ) :=
    Int.cast_nonneg (sinDen_pos (rangeUnit_pos C j)).le
  rw [stepSin, centreLeft_sub, centreRight_add, sinPiLower_div (rangeUnit_pos C j),
    sinPiLower_div (rangeUnit_pos C j), sinStep, min_div_div_right hd, Int.cast_min]

theorem stepHeight_eq (j : Fin D.numTerms) (T : ℕ) :
    stepHeight C P j ((T : ℚ) / 16) = (heightStep C P j T : ℚ) / heightUnit C j := by
  have h := Rat.num_div_den (C.halfIm j)
  have hd : (0 : ℚ) < ((C.halfIm j).den : ℚ) := Nat.cast_pos.2 (C.halfIm j).den_pos
  set K : ℚ := 2 ^ 24 * ((C.halfIm j).den : ℚ)
  have hK : 0 < K := by positivity
  have hl : (lowerForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 - (T : ℚ) / 16 * C.halfIm j =
      ((lowerForm (D.term j).coeff P.saddleIm * 16 * (C.halfIm j).den -
        T * (C.halfIm j).num * ((2 ^ 20 : ℕ) : ℤ) : ℤ) : ℚ) / K := by
    conv_lhs => rw [← h]
    simp only [K]
    push_cast
    field_simp
    ring
  have hu : -((upperForm (D.term j).coeff P.saddleIm : ℚ) / 2 ^ 20 + (T : ℚ) / 16 * C.halfIm j) =
      ((-(upperForm (D.term j).coeff P.saddleIm * 16 * (C.halfIm j).den +
        T * (C.halfIm j).num * ((2 ^ 20 : ℕ) : ℤ)) : ℤ) : ℚ) / K := by
    conv_lhs => rw [← h]
    simp only [K]
    push_cast
    field_simp
    ring
  rw [stepHeight, hl, hu, max_div_div_right hK.le, ← Int.cast_max,
    show (0 : ℚ) = ((0 : ℤ) : ℚ) / K by simp, max_div_div_right hK.le, ← Int.cast_max,
    heightStep, heightUnit, piLower]
  simp only [K]
  push_cast
  field_simp
  ring

theorem ceil_stepBound (j : Fin D.numTerms) (T : ℕ) :
    ⌈stepBound C S P j ((T : ℚ) / 16) * 2 ^ 12⌉ = stepCeil C S P j T := by
  set K := sinDen (rangeUnit C j) with hKdef
  set L := heightUnit C j with hLdef
  have hK : (K : ℚ) ≠ 0 := Int.cast_ne_zero.2 (sinDen_pos (rangeUnit_pos C j)).ne'
  have hL : (L : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by
    have := (C.halfIm j).den_pos
    simp only [L, heightUnit]
    positivity)
  set W := sinStep C S j T * L * (sinStep C S j T * L) with hW
  set V := heightStep C P j T * K * (heightStep C P j T * K) with hV
  set Z := K * L * (K * L) with hZ
  have e : stepBound C S P j ((T : ℚ) / 16) * 2 ^ 12 =
      (((2 ^ 12 : ℕ) : ℤ) * ((3 * Z - 2 * W + 2 * V) * Z) : ℤ) /
        (((W + V) * (W + V) : ℤ) : ℚ) := by
    rw [stepBound, stepSin_eq, stepHeight_eq, ← hKdef, ← hLdef, hW, hV, hZ]
    push_cast
    field_simp
    ring
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg (W + V))
  rw [e, hd, Int.cast_natCast, Rat.ceil_intCast_div_natCast, ← hd]
  simp only [stepCeil, hW, hV, hZ, hKdef, hLdef]

theorem stepTest_of_stepOk {j : Fin D.numTerms} {T : ℕ} (h : stepOk C S j T = true) :
    stepTest C S j ((T : ℚ) / 16) = true := by
  obtain ⟨hl, hr, hs⟩ := of_decide_eq_true h
  have hq : (0 : ℚ) < (rangeUnit C j : ℚ) := Int.cast_pos.2 (rangeUnit_pos C j)
  rw [stepTest, decide_eq_true_eq, centreLeft_sub, centreRight_add, stepSin_eq, div_lt_one hq]
  exact ⟨div_pos (Int.cast_pos.2 hl) hq, Int.cast_lt.2 hr,
    div_pos (Int.cast_pos.2 hs) (Int.cast_pos.2 (sinDen_pos (rangeUnit_pos C j)))⟩

variable {F C S P} {u : ℂ}

/-- The imaginary part of an argument at the saddle. -/
theorem im_arg_mem (hu : S.root.IsRoot u) (h : ∀ k, S.checkIm k (P.saddleIm.range k) = true)
    (j : Fin D.numTerms) :
    (lowerForm (D.term j).coeff P.saddleIm : ℝ) / 2 ^ 20 ≤ ((D.term j).arg (S.point u)).im ∧
      ((D.term j).arg (S.point u)).im ≤ (upperForm (D.term j).coeff P.saddleIm : ℝ) / 2 ^ 20 := by
  have hbox : P.saddleIm.Mem (2 ^ 20) fun k => (S.point u k).im := fun k => by
    obtain ⟨a, b⟩ := SaddleData.im_point_mem hu (h k)
    rw [div_le_iff₀ (by positivity)] at a
    rw [le_div_iff₀ (by positivity)] at b
    exact ⟨a, b⟩
  obtain ⟨a, b⟩ := linearForm_mem (c := (D.term j).coeff) hbox
  have e : ∑ i, ((D.term j).coeff i : ℝ) * ((S.point u i).im * 2 ^ 20) =
      ((D.term j).arg (S.point u)).im * 2 ^ 20 := by
    simp [DilogTerm.arg, Finset.sum_mul, mul_assoc]
  rw [e] at a b
  exact ⟨(div_le_iff₀ (by positivity)).2 a, (le_div_iff₀ (by positivity)).2 b⟩

/-- The bound of a step holds on it. -/
theorem norm_deriv_five_le (hu : S.root.IsRoot u) (hS : S.check D = true)
    {j : Fin D.numTerms} (hIm : ∀ k, S.checkIm k (P.saddleIm.range k) = true) {t : ℚ}
    (h : stepTest C S j t = true) {d : ℂ} (hre : |d.re| ≤ C.halfRe j) (him : |d.im| ≤ C.halfIm j)
    {r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ (t : ℝ)) :
    ‖(1 + 2 * Complex.cos (π * ((D.term j).arg (S.point u) + r * d)) ^ 2) /
        Complex.sin (π * ((D.term j).arg (S.point u) + r * d)) ^ 4‖ ≤ (stepBound C S P j t : ℝ) := by
  obtain ⟨hl, hh, hs⟩ := of_decide_eq_true h
  set a := (D.term j).arg (S.point u)
  set s := stepSin C S j t
  set H := stepHeight C P j t
  have ht0 : 0 ≤ t := (Rat.cast_nonneg (K := ℝ)).1 (hr0.trans hrt)
  obtain ⟨c1, c2⟩ := CoreCertificate.centre_mem hu hS j
  obtain ⟨g1, g2⟩ := im_arg_mem hu hIm j
  have hx : |r * d.re| ≤ (t : ℝ) * C.halfRe j := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul hrt hre (abs_nonneg _) (Rat.cast_nonneg.2 ht0)
  have hy : |r * d.im| ≤ (t : ℝ) * C.halfIm j := by
    rw [abs_mul, abs_of_nonneg hr0]
    exact mul_le_mul hrt him (abs_nonneg _) (Rat.cast_nonneg.2 ht0)
  have hX : 0 ≤ t * C.halfRe j :=
    (Rat.cast_nonneg (K := ℝ)).1 (by push_cast; exact (abs_nonneg _).trans hx)
  have hlr : CoreCertificate.centreLeft S j ≤ CoreCertificate.centreRight S j :=
    (Rat.cast_le (K := ℝ)).1 (c1.trans c2)
  set l := CoreCertificate.centreLeft S j - t * C.halfRe j with hldef
  set m := CoreCertificate.centreRight S j + t * C.halfRe j with hmdef
  have hlm : l ≤ m := by rw [hldef, hmdef]; linarith
  have hl' : (0 : ℝ) ≤ (l : ℝ) := Rat.cast_nonneg.2 hl.le
  have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hh.le
  have hmem : (a + r * d).re ∈ Set.Icc (l : ℝ) (m : ℝ) := by
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    rw [hldef, hmdef]
    push_cast
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    constructor <;> linarith
  have hsin : (s : ℝ) ≤ Real.sin (π * (a + r * d).re) :=
    le_sin_pi_of_mem hl' hm'
      ((Rat.cast_le.2 (min_le_left _ _)).trans (sinPiLower_le hl.le (hlm.trans hh.le)))
      ((Rat.cast_le.2 (min_le_right _ _)).trans (sinPiLower_le (hl.le.trans hlm) hh.le)) hmem
  have hH : 0 ≤ H := mul_nonneg (by norm_num [piLower]) (le_max_left _ _)
  have hheight : (H : ℝ) ≤ |Real.sinh (π * (a + r * d).im)| := by
    rw [Real.abs_sinh]
    refine le_trans ?_ (Real.self_le_sinh_iff.2 (abs_nonneg _))
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simp only [H, stepHeight]
    push_cast
    obtain ⟨y1, y2⟩ := abs_le.1 hy
    refine mul_le_mul GridTable.between_pi.1 (max_le (abs_nonneg _) (max_le
      (le_trans ?_ (le_abs_self _)) (le_trans ?_ (neg_le_abs _)))) (le_max_left _ _)
      Real.pi_pos.le <;>
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      linarith
  refine (norm_one_add_two_cos_sq_div_sin_pow_four_le (Rat.cast_pos.2 hs) hsin
    (Rat.cast_nonneg.2 hH) hheight).trans_eq ?_
  simp only [stepBound, s, H]
  push_cast
  rfl

/-- The real cubic form at the saddle in units of `π²`. -/
theorem cubicTensorRe_eq (hu : S.root.IsRoot u) (hS : S.check D = true) (a b c : Fin n) :
    cubicTensorRe D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c =
      π ^ 2 * (∑ j, RatPair.value (C.cubicPair P j a b c) *
        (CoreCertificate.saddleValue S u j * (1 + CoreCertificate.saddleValue S u j))).re := by
  rw [cubicTensorRe, ← Complex.neg_re, ← Complex.re_ofReal_mul, ← sum_neg_distrib, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [CoreCertificate.cubicPair, value_mul, value_ofRat, CoreCertificate.planeDir_eq,
    mul_comm (6 : ℂ) (Complex.sin _ ^ 2), ← div_div, CoreCertificate.pi_sq_div_sin_sq hu hS]
  push_cast
  ring

/-- The coefficient of the cubic form is symmetric. -/
theorem cubicPair_comm (j : Fin D.numTerms) (a b c : Fin n) :
    C.cubicPair P j b a c = C.cubicPair P j a b c ∧
      C.cubicPair P j a c b = C.cubicPair P j a b c := by
  constructor <;> simp only [CoreCertificate.cubicPair, RatPair.mul, Prod.mk.injEq] <;>
    constructor <;> ring

/-- The test of one entry on ordered indices serves all, as the cubic form is symmetric. -/
theorem cubicTest_of_sorted (h : ∀ a b c, (F.cubic a b c = F.cubic b a c ∧
    F.cubic a b c = F.cubic a c b) ∧ (a ≤ b → b ≤ c → F.cubicTest C P a b c = true)) :
    ∀ a b c, F.cubicTest C P a b c = true := by
  refine forall_of_sorted (fun a b c h' => ?_) (fun a b c h' => ?_) fun a b c => (h a b c).2
  all_goals
    first
      | rw [show F.cubicTest C P b a c = F.cubicTest C P a b c by
          simp only [cubicTest, (h a b c).1.1, (cubicPair_comm _ a b c).1]]
        exact h'
      | rw [show F.cubicTest C P a c b = F.cubicTest C P a b c by
          simp only [cubicTest, (h a b c).1.2, (cubicPair_comm _ a b c).2]]
        exact h'

/-- The squared contraction of the cubic form. -/
theorem sum_cubicTensorRe_sq_le (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hv : ∀ j, Near (CoreCertificate.saddleValue S u j) (C.value j) (C.error j))
    (h : ∀ a b c, F.cubicTest C P a b c = true) (w : Fin n → ℝ) :
    ∑ b, ∑ c, (∑ a, cubicTensorRe D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c *
        w a) ^ 2 ≤
      (piUpper : ℝ) ^ 4 / 2 ^ 40 *
        (1025 / 1024 * ∑ b, ∑ c, (∑ a, (F.cubic a b c : ℝ) * w a) ^ 2 +
          1025 * (n : ℝ) ^ 3 * (F.cubicErr : ℝ) ^ 2 * sqSum w) := by
  set t := fun a b c => (∑ j, RatPair.value (C.cubicPair P j a b c) *
    (CoreCertificate.saddleValue S u j * (1 + CoreCertificate.saddleValue S u j))).re * 2 ^ 20
    with ht
  have hT : ∀ a b c, |t a b c - F.cubic a b c| ≤ (F.cubicErr : ℝ) := fun a b c => by
    have hq := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true (h a b c))
    have hn := (near_sum univ fun j _ =>
      ((hv j).mul_one_add.mul_left (C.cubicPair P j a b c))).abs_re_sub_le
    set r := (∑ j, RatPair.mul (C.cubicPair P j a b c) (C.valueSq j)).1
    rw [Rat.cast_add, Rat.cast_abs, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_intCast, show (((2 : ℚ) ^ 20 : ℚ) : ℝ) = (2 : ℝ) ^ 20 by norm_num] at hq
    rw [show t a b c - F.cubic a b c = ((∑ j, RatPair.value (C.cubicPair P j a b c) *
        (CoreCertificate.saddleValue S u j * (1 + CoreCertificate.saddleValue S u j))).re -
          (r : ℝ)) * 2 ^ 20 + ((r : ℝ) * 2 ^ 20 - F.cubic a b c) by simp only [ht]; ring]
    refine (abs_add_le _ _).trans (le_trans ?_ hq)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 20 by positivity), add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity))
  have hsum : ∀ b c, (∑ a, t a b c * w a) ^ 2 ≤
      1025 / 1024 * (∑ a, (F.cubic a b c : ℝ) * w a) ^ 2 +
        1025 * ((n : ℝ) * (F.cubicErr : ℝ) ^ 2 * sqSum w) := fun b c => by
    set x := ∑ a, (F.cubic a b c : ℝ) * w a
    set y := ∑ a, (t a b c - F.cubic a b c) * w a
    have hy : y ^ 2 ≤ (n : ℝ) * (F.cubicErr : ℝ) ^ 2 * sqSum w := by
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (sqSum_nonneg w))
      refine (sum_le_card_nsmul univ _ ((F.cubicErr : ℝ) ^ 2) fun a _ => ?_).trans_eq (by simp)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hT a b c) 2
    rw [show ∑ a, t a b c * w a = x + y by simp [x, y, sub_mul]]
    nlinarith [sq_nonneg (x - 1024 * y)]
  have e : ∀ b c, (∑ a,
      cubicTensorRe D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c *
      w a) ^ 2 = π ^ 4 / 2 ^ 40 * (∑ a, t a b c * w a) ^ 2 := fun b c => by
    have e1 : ∑ a, cubicTensorRe D (S.point u) (planeMatrix P.slantMatrix C.basisMatrix) a b c *
        w a = π ^ 2 / 2 ^ 20 * ∑ a, t a b c * w a := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [cubicTensorRe_eq hu hS]; simp only [ht]; ring
    rw [e1, mul_pow]
    ring
  calc ∑ b, ∑ c, (∑ a, cubicTensorRe D (S.point u)
          (planeMatrix P.slantMatrix C.basisMatrix) a b c * w a) ^ 2
      = π ^ 4 / 2 ^ 40 * ∑ b, ∑ c, (∑ a, t a b c * w a) ^ 2 := by simp only [e, mul_sum]
    _ ≤ (piUpper : ℝ) ^ 4 / 2 ^ 40 * ∑ b, ∑ c, (1025 / 1024 *
        (∑ a, (F.cubic a b c : ℝ) * w a) ^ 2 +
          1025 * ((n : ℝ) * (F.cubicErr : ℝ) ^ 2 * sqSum w)) :=
      mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ Real.pi_pos.le
        GridTable.between_pi.2 4) (by positivity))
        (sum_le_sum fun b _ => sum_le_sum fun c _ => hsum b c)
        (sum_nonneg fun b _ => sum_nonneg fun c _ => sq_nonneg _) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A weighted sum of squares of linear forms as a quadratic form. -/
theorem sum_weight_mul_sq {ι : Type*} [Fintype ι] (c : ι → ℝ) (f : ι → Fin n → ℝ)
    (w : Fin n → ℝ) :
    ∑ i, c i * (∑ a, f i a * w a) ^ 2 =
      ∑ a, ∑ b, (∑ i, c i * (f i a * f i b)) * (w a * w b) := by
  simp only [sq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

/-- The tested form is nonnegative. -/
theorem quad_entry_nonneg (h : schurPos n (F.intEntry C P) = true) (w : Fin n → ℝ) :
    0 ≤ ∑ a, ∑ b, (F.entry C P a b : ℝ) * (w a * w b) :=
  quad_nonneg_of_schurPos_floor (F.entry C P) (fun a b => by
    simp only [entry, eq_comm (a := a) (b := b), mul_comm (F.cubic a _ _),
      mul_comm (C.dir P _ a).1, mul_comm (C.dir P _ a).2]) h w

/-- **The decay on the ball of a checked core certificate.** -/
theorem potential_le (hu : S.root.IsRoot u) (hS : S.check D = true) (hC : C.check S P = true)
    (hF : F.check C S P = true) {x₀ v : Fin n → ℝ} (hz : complexPoint x₀ v = S.point u)
    (hcrit : ∀ q, D.lineDeriv (complexPoint x₀ v) q = 0) {w : Fin n → ℝ}
    (hw : sqSum w ≤ (C.toBudget S P).radiusSq) :
    (D.potential (complexPoint (x₀ + C.basisMatrix *ᵥ w)
        (v + P.slantMatrix *ᵥ (C.basisMatrix *ᵥ w)))).re ≤
      (D.potential (complexPoint x₀ v)).re - (C.toBudget S P).decay / 2 * sqSum w := by
  have hH := CoreCertificate.holds hu hS hC
  simp only [CoreCertificate.check, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨hIm, hterm⟩, -⟩, -⟩ := hC
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hF
  obtain ⟨⟨⟨⟨hρ, hrest⟩, hcub⟩, hquart⟩, hschur⟩ := hF
  rw [complexPoint_add_planeVec, hz]
  rw [hz] at hcrit
  set z₀ := S.point u
  set M := planeMatrix P.slantMatrix C.basisMatrix
  have hρ' : (0 : ℝ) < (F.share : ℝ) := Rat.cast_pos.2 hρ
  have hR : (0 : ℝ) ≤ (C.radiusSq : ℝ) := hH.radiusSq_nonneg
  have hrest' := fun j => by
    have h := hrest j
    simp only [remainderTest, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  have hK : ∀ j, (0 : ℝ) ≤ (F.remainder j : ℝ) := fun j => Rat.cast_nonneg.2 (hrest' j).2.1
  have hv := fun j => CoreCertificate.near_saddleValue hu hS
    (CoreCertificate.termTest_spec (hterm j)).1
  refine re_potential_le_of_taylor D (R := (C.radiusSq : ℝ)) (K := fun j => (F.remainder j : ℝ))
    (P := fun j => (C.sq P j : ℝ)) (α := (F.quartic.upper : ℝ))
    (q := fun j => (π : ℂ) ^ 3 * Complex.cos (π * (D.term j).arg z₀) /
      (12 * Complex.sin (π * (D.term j).arg z₀) ^ 3))
    hρ' (Rat.cast_nonneg.2 F.quartic.upper_nonneg) hcrit hK
    (fun j => (CoreCertificate.sum_norm_dir_sq j).le)
    (fun j w' hw' => ?_) (QuarticBound.re_sum_pow_four_le hu hS hv hquart) (fun w' => ?_) hw
  · obtain ⟨hok, h0, hbound⟩ := hrest' j
    have hstep : ∀ i : Fin 16, stepTest C S j ((((i : ℕ) : ℚ) + 1) / 16) = true := fun i => by
      simpa using stepTest_of_stepOk C S (hok i)
    set wsum : ℚ := ∑ i : Fin 16, (⌈stepBound C S P j (((i : ℕ) + 1) / 16) * 2 ^ 12⌉ : ℤ) *
      ((1 - (i : ℕ) / 16) ^ 5 - (1 - ((i : ℕ) + 1) / 16) ^ 5) with hsum
    have hstepSum : (stepSum C S P j : ℚ) / ((2 ^ 12 * 16 ^ 5 : ℕ) : ℚ) = wsum / 2 ^ 12 := by
      rw [hsum, stepSum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← ceil_stepBound C S P j ((i : ℕ) + 1)]
      have hi := i.isLt
      have hw : (15 - (i : ℕ)) ^ 5 ≤ (16 - (i : ℕ)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      push_cast [Nat.cast_sub hw, Nat.cast_sub (show (i : ℕ) ≤ 15 by omega),
        Nat.cast_sub (show (i : ℕ) ≤ 16 by omega)]
      field_simp
      ring
    rw [hstepSum] at hbound
    set d := ∑ a, planeDir D M j a * (w' a : ℂ)
    have hre := abs_re_sum_le _ w' (hH.term j).sqRe_le (hH.term j).re_nonneg (hH.term j).re_le hw'
    have him := abs_im_sum_le _ w' (hH.term j).im_nonneg (hH.term j).im_le hw'
    obtain ⟨b1, b2, -, -⟩ := CoreCertificate.le_sin_range hu hS
      (CoreCertificate.termTest_spec (hterm j)).2.1
      (CoreCertificate.termTest_spec (hterm j)).2.2.2.1
    have hq : 0 ≤ |((D.term j).shift).re| / (C.level : ℝ) := by positivity
    have hX : (0 : ℝ) ≤ (C.halfRe j : ℝ) := (hH.term j).re_nonneg
    simp only [CoreCertificate.toBudget, CoreCertificate.termBound] at hre him
    have hmem : ((D.term j).arg z₀).re ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem' : ((D.term j).arg z₀ + d).re ∈ Set.Ioo (0 : ℝ) 1 := by
      obtain ⟨x1, x2⟩ := abs_le.1 hre
      constructor <;> simp only [Complex.add_re] <;> linarith
    refine (norm_dilog_taylor_four_le hmem hmem' (N := 16) (by norm_num)
      (v := fun i => ((⌈stepBound C S P j (((i : ℕ) + 1) / 16) * 2 ^ 12⌉ : ℤ) : ℝ) / 2 ^ 12)
      fun i r hr => ?_).trans ?_
    · have hr0 : (0 : ℝ) ≤ r := le_trans (by positivity) hr.1
      refine (norm_deriv_five_le hu hS hIm (hstep i) hre him hr0 (hr.2.trans_eq ?_)).trans ?_
      · push_cast
        rfl
      · rw [le_div_iff₀ (by positivity)]
        have := (Rat.cast_le (K := ℝ)).2
          (Int.le_ceil (stepBound C S P j (((i : ℕ) + 1) / 16) * 2 ^ 12))
        push_cast at this ⊢
        exact this
    · set G := π ^ 4 / 60 * ∑ i : Fin 16,
        ((⌈stepBound C S P j (((i : ℕ) + 1) / 16) * 2 ^ 12⌉ : ℤ) : ℝ) / 2 ^ 12 *
          ((1 - (i : ℕ) / (16 : ℕ)) ^ 5 - (1 - ((i : ℕ) + 1) / (16 : ℕ)) ^ 5) with hG
      have hw0 : ∀ i : Fin 16, (0 : ℝ) ≤
          ((⌈stepBound C S P j (((i : ℕ) + 1) / 16) * 2 ^ 12⌉ : ℤ) : ℝ) / 2 ^ 12 *
            ((1 - (i : ℕ) / (16 : ℕ)) ^ 5 - (1 - ((i : ℕ) + 1) / (16 : ℕ)) ^ 5) := fun i => by
        have hi : ((i : ℕ) : ℝ) + 1 ≤ 16 := by exact_mod_cast i.isLt
        refine mul_nonneg (div_nonneg (Int.cast_nonneg (Int.ceil_nonneg (mul_nonneg ?_
          (by positivity)))) (by positivity)) (sub_nonneg.2 (pow_le_pow_left₀ ?_ ?_ 5))
        · have := (norm_nonneg _).trans (norm_deriv_five_le hu hS hIm (hstep i) hre him
            (r := 0) le_rfl (by push_cast; positivity))
          exact Rat.cast_nonneg.1 this
        · push_cast; linarith
        · push_cast; linarith
      have hG0 : 0 ≤ G := mul_nonneg (by positivity) (sum_nonneg fun i _ => hw0 i)
      have hGle : G ≤ ((piUpper ^ 4 / 60 * (wsum / 2 ^ 12) : ℚ) : ℝ) := by
        rw [hG, hsum]
        push_cast
        refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀
          Real.pi_pos.le GridTable.between_pi.2 4) (by norm_num))
          (sum_nonneg fun i _ => ?_)).trans_eq ?_
        · simpa using hw0 i
        · rw [sum_div]
          exact congrArg _ (sum_congr rfl fun i _ => by ring)
      have hd : ‖d‖ ^ 2 ≤ (C.sq P j : ℝ) * C.radiusSq :=
        (norm_sum_sq_le _ w').trans (mul_le_mul (CoreCertificate.sum_norm_dir_sq j).le hw'
          (sqSum_nonneg w') ((sum_nonneg fun a _ => sq_nonneg _).trans
            (CoreCertificate.sum_norm_dir_sq j).le))
      have hprod : G * ‖d‖ ≤ (F.remainder j : ℝ) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (Rat.cast_nonneg.2 h0) ?_
        have hb : ((piUpper ^ 4 / 60 * (wsum / 2 ^ 12) : ℚ) : ℝ) ^ 2 *
            ((C.sq P j : ℝ) * (C.radiusSq : ℝ)) ≤ (F.remainder j : ℝ) ^ 2 := by
          exact_mod_cast hbound
        rw [mul_pow]
        exact (mul_le_mul (pow_le_pow_left₀ hG0 hGle 2) hd (sq_nonneg _) (sq_nonneg _)).trans hb
      calc G * ‖d‖ ^ 5 = G * ‖d‖ * ‖d‖ ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)
  · have hq := (abs_le.1 (hH.hessRe_le w')).2
    simp only [CoreCertificate.toBudget] at hq ⊢
    have hc := sum_cubicTensorRe_sq_le hu hS hv (cubicTest_of_sorted hcub) w'
    set G := ∑ b, ∑ c, (∑ a, (F.cubic a b c : ℝ) * w' a) ^ 2
    set E := ∑ j, |((D.term j).sign : ℝ)| * (F.remainder j : ℝ) * (C.sq P j : ℝ) *
      ‖∑ a, planeDir D M j a * w' a‖ ^ 2
    have e : ∑ a, ∑ b, (F.entry C P a b : ℝ) * (w' a * w' b) =
        (1 - C.hessRe - C.decay - F.share - 2 * C.radiusSq * (F.quartic.upper : ℝ) -
            1025 * (F.cubicFactor C : ℝ) * (n : ℝ) ^ 3 * (F.cubicErr : ℝ) ^ 2) * sqSum w' -
          1025 / 1024 * (F.cubicFactor C : ℝ) * G - 2 * C.radiusSq * E := by
      have hG : G = ∑ a, ∑ b, (∑ x, ∑ y, (F.cubic a x y : ℝ) * F.cubic b x y) *
          (w' a * w' b) := by
        have := sum_weight_mul_sq (fun _ : Fin n × Fin n => (1 : ℝ))
          (fun p a => (F.cubic a p.1 p.2 : ℝ)) w'
        simpa [G, Fintype.sum_prod_type] using this
      have hE : E = ∑ a, ∑ b, (∑ j, |((D.term j).sign : ℝ)| * (F.remainder j : ℝ) *
          (C.sq P j : ℝ) * (((C.dir P j a).1 : ℝ) * (C.dir P j b).1 +
            ((C.dir P j a).2 : ℝ) * (C.dir P j b).2)) * (w' a * w' b) := by
        simp only [mul_add, sum_add_distrib, add_mul, ← sum_weight_mul_sq]
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_add, Complex.sq_norm, Complex.normSq_apply]
        simp [M, CoreCertificate.planeDir_eq, RatPair.value, sq]
      have hd : ∀ c : ℝ, c * sqSum w' =
          ∑ a, ∑ b, (if a = b then c else 0) * (w' a * w' b) := fun c => by
        simp [sqSum, mul_sum, sq]
      rw [hG, hE, hd, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun b _ => ?_
      simp only [entry]
      split_ifs <;> push_cast <;> ring
    have hpos := quad_entry_nonneg hschur w'
    rw [e, cubicFactor] at hpos
    push_cast at hpos
    have hc' := mul_le_mul_of_nonneg_left hc (div_nonneg hR hρ'.le)
    simp only [M, z₀] at hq ⊢
    linarith

end PlaneForm

end VolumeConjecture.ModularityAux

end
