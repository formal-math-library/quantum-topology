import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.AlgebraicCertificate

/-!
# Certified relations between logarithms of algebraic numbers

An integral combination of principal logarithms of elements of a number field with a chosen root
is a given multiple of `2 π I` when the exponentiated identity holds in the field and rational
bounds on the arguments leave one possibility for the multiple.

## Main definitions

* `VolumeConjecture.Expansion.Ball.argInterval`: bounds on arguments in units of
  `π / 2 ^ argPrecision`.
* `VolumeConjecture.Expansion.RootData.prodFrac`: products of integer powers of fractions.
* `VolumeConjecture.Expansion.RootData.logTest`: the test of a relation.

## Main results

* `VolumeConjecture.Expansion.RootData.IsRoot.sum_log_eq_zero`
-/

noncomputable section

open Complex Finset
open scoped Real

namespace VolumeConjecture.Expansion

/-- The number of halvings in the bounds on arguments. -/
def argPrecision : ℕ := 16

/-- The bounds on the argument of a number of the upper half-plane in the ball. -/
def Ball.upperArgInterval (b : Ball) : ℤ × ℤ :=
  (2 ^ argPrecision - (b.star.neg.argBound argPrecision : ℤ), b.argBound argPrecision)

/-- The ball turned by a quarter turn. -/
def Ball.rotate (b : Ball) : Ball :=
  ⟨-b.im, b.re, b.rad⟩

/-- Bounds on the argument of a number in the ball, in units of `π / 2 ^ argPrecision`; the
trivial ones where the ball meets the negative real axis. -/
def Ball.argInterval (b : Ball) : ℤ × ℤ :=
  if b.imPos then b.upperArgInterval
  else if b.imNeg then (-b.star.upperArgInterval.2, -b.star.upperArgInterval.1)
  else if b.rePos then (b.rotate.upperArgInterval.1 - 2 ^ (argPrecision - 1),
    b.rotate.upperArgInterval.2 - 2 ^ (argPrecision - 1))
  else (-2 ^ argPrecision, 2 ^ argPrecision)

/-- A real number lies between integer bounds in units of `π / 2 ^ argPrecision`. -/
def InAngle (I : ℤ × ℤ) (θ : ℝ) : Prop :=
  (I.1 : ℝ) * π ≤ θ * 2 ^ argPrecision ∧ θ * 2 ^ argPrecision ≤ (I.2 : ℝ) * π

/-- The bounds on an integer multiple. -/
def scaleInterval (c : ℤ) (I : ℤ × ℤ) : ℤ × ℤ :=
  if 0 ≤ c then (c * I.1, c * I.2) else (c * I.2, c * I.1)

variable {S : ℕ} {b : Ball} {z : ℂ} {θ : ℝ}

/-- Multiples lie between the multiples of the bounds. -/
theorem InAngle.scale {I : ℤ × ℤ} (h : InAngle I θ) (c : ℤ) :
    InAngle (scaleInterval c I) (c * θ) := by
  obtain ⟨h1, h2⟩ := h
  rw [scaleInterval]
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    constructor <;> push_cast <;> nlinarith
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    constructor <;> push_cast <;> nlinarith

/-- Sums lie between the sums of the bounds. -/
theorem InAngle.sum {ι : Type*} (s : Finset ι) {I : ι → ℤ × ℤ} {θ : ι → ℝ}
    (h : ∀ i ∈ s, InAngle (I i) (θ i)) :
    InAngle (∑ i ∈ s, (I i).1, ∑ i ∈ s, (I i).2) (∑ i ∈ s, θ i) := by
  simp only [InAngle, Int.cast_sum, Finset.sum_mul]
  exact ⟨sum_le_sum fun i hi => (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩

/-- The bounds on the argument in the upper half-plane hold. -/
theorem Ball.Contains.inAngle_upper (hS : 0 < S) (hz : b.Contains S z) (him : 0 < z.im) :
    InAngle b.upperArgInterval z.arg := by
  have hπ := Real.pi_pos
  have h1 := Ball.arg_lt_argBound argPrecision S b z hS hz him
  have h2 := Ball.arg_lt_argBound argPrecision S b.star.neg (-(starRingEnd ℂ z)) hS hz.star.neg
    (by simpa using him)
  have hne : z.arg ≠ π := fun e => him.ne' (arg_eq_pi_iff.1 e).2
  have harg : (-(starRingEnd ℂ z)).arg = π - z.arg := by
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him), Complex.arg_conj, if_neg hne]
    ring
  rw [lt_div_iff₀ (by positivity)] at h1 h2
  rw [harg] at h2
  constructor <;> simp only [upperArgInterval, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_natCast] <;> nlinarith

/-- The bounds on the argument hold. -/
theorem Ball.Contains.inAngle (hS : 0 < S) (hz : b.Contains S z) :
    InAngle b.argInterval z.arg := by
  have hπ := Real.pi_pos
  rw [Ball.argInterval]
  split_ifs with h1 h2 h3
  · exact hz.inAngle_upper hS (hz.im_pos h1)
  · have him := hz.im_neg h2
    have hne : z.arg ≠ π := fun e => him.ne (arg_eq_pi_iff.1 e).2
    have h := hz.star.inAngle_upper hS (by simpa using him)
    rw [Complex.arg_conj, if_neg hne] at h
    obtain ⟨a, c⟩ := h
    constructor <;> push_cast <;> linarith
  · have hre := hz.re_pos h3
    have hrot : b.rotate.Contains S (I * z) := by
      refine le_of_eq_of_le ?_ hz
      conv_rhs => rw [← one_mul ‖_‖, ← norm_I, ← norm_mul]
      congr 1
      simp [Ball.rotate]
      linear_combination (b.im : ℂ) * I_sq
    have habs := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
    have harg : (I * z).arg = π / 2 + z.arg := by
      rw [Complex.arg_mul I_ne_zero (fun e => by simp [e] at hre)
        ⟨by rw [arg_I]; linarith [habs.1], by rw [arg_I]; linarith [habs.2]⟩, arg_I]
    have h := hrot.inAngle_upper hS (by simpa using hre)
    rw [harg] at h
    obtain ⟨a, c⟩ := h
    have e : (2 : ℝ) ^ argPrecision = 2 * 2 ^ (argPrecision - 1) := by norm_num [argPrecision]
    constructor <;> push_cast <;> nlinarith
  · have := abs_le.1 (Complex.abs_arg_le_pi z)
    have e : (0 : ℝ) < 2 ^ argPrecision := by positivity
    constructor <;> push_cast <;> nlinarith

/-! ### Fractions -/

/-- A power of a coefficient list. -/
def RootData.powElt (R : RootData) (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => R.mulElt p (powElt R p k)

/-- An integer power of a fraction. -/
def RootData.powFrac (R : RootData) (x : List ℤ × List ℤ) : ℤ → List ℤ × List ℤ
  | Int.ofNat k => (R.powElt x.1 k, R.powElt x.2 k)
  | Int.negSucc k => (R.powElt x.2 (k + 1), R.powElt x.1 (k + 1))

/-- A product of integer powers of fractions. -/
def RootData.prodFrac (R : RootData) {m : ℕ} (x : Fin m → List ℤ × List ℤ) (e : Fin m → ℤ) :
    List ℤ × List ℤ :=
  (List.finRange m).foldr (fun i acc => (R.mulElt (R.powFrac (x i) (e i)).1 acc.1,
    R.mulElt (R.powFrac (x i) (e i)).2 acc.2)) ([1], [1])

/-- One minus a fraction. -/
def RootData.oneSub (x : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (RootData.subElt x.2 x.1, x.2)

/-- The product of two fractions. -/
def RootData.mulFrac (R : RootData) (x y : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (R.mulElt x.1 y.1, R.mulElt x.2 y.2)

/-- Two fractions agree on cross multiplication. -/
def RootData.eqFrac (R : RootData) (x y : List ℤ × List ℤ) : Bool :=
  RootData.eqElt (R.mulElt x.1 y.2) (R.mulElt y.1 x.2)

variable {R : RootData} {u : ℂ}

/-- The value of a power. -/
theorem RootData.IsRoot.coeffValue_powElt (h : R.IsRoot u) (p : List ℤ) :
    ∀ k, coeffValue u (R.powElt p k) = coeffValue u p ^ k
  | 0 => by simp [RootData.powElt]
  | k + 1 => by simp [RootData.powElt, h.coeffValue_mulElt, h.coeffValue_powElt p k, pow_succ']

/-- The value of an integer power. -/
theorem RootData.IsRoot.fracValue_powFrac (h : R.IsRoot u) (x : List ℤ × List ℤ) (k : ℤ) :
    fracValue u (R.powFrac x k) = fracValue u x ^ k := by
  rcases k with k | k
  · simp [fracValue, RootData.powFrac, h.coeffValue_powElt, div_pow]
  · simp [fracValue, RootData.powFrac, h.coeffValue_powElt, div_pow, zpow_negSucc, inv_div]

/-- The value of a product of powers. -/
theorem RootData.IsRoot.fracValue_prodFrac (h : R.IsRoot u) {m : ℕ}
    (x : Fin m → List ℤ × List ℤ) (e : Fin m → ℤ) :
    fracValue u (R.prodFrac x e) = ∏ i, fracValue u (x i) ^ e i := by
  rw [RootData.prodFrac, Fin.prod_univ_def]
  induction List.finRange m with
  | nil => simp [fracValue]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← h.fracValue_powFrac]
    simp [fracValue, h.coeffValue_mulElt, mul_div_mul_comm]

/-- The value of one minus a fraction. -/
theorem fracValue_oneSub {x : List ℤ × List ℤ} (hx : coeffValue u x.2 ≠ 0) :
    fracValue u (RootData.oneSub x) = 1 - fracValue u x := by
  simp [fracValue, RootData.oneSub, RootData.coeffValue_subElt, sub_div, div_self hx]

/-- The value of a product of two fractions. -/
theorem RootData.IsRoot.fracValue_mulFrac (h : R.IsRoot u) (x y : List ℤ × List ℤ) :
    fracValue u (R.mulFrac x y) = fracValue u x * fracValue u y := by
  simp [fracValue, RootData.mulFrac, h.coeffValue_mulElt, mul_div_mul_comm]

/-- Fractions found equal have equal values. -/
theorem RootData.IsRoot.fracValue_eq_of_eqFrac (h : R.IsRoot u) {x y : List ℤ × List ℤ}
    (hx : coeffValue u x.2 ≠ 0) (hy : coeffValue u y.2 ≠ 0) (he : R.eqFrac x y = true) :
    fracValue u x = fracValue u y := by
  have e := RootData.coeffValue_eq_of_eqElt (u := u) he
  rw [h.coeffValue_mulElt, h.coeffValue_mulElt] at e
  exact (div_eq_div_iff hx hy).2 e

/-- Where numerator and denominator are not zero, the ball bounds the argument of a fraction. -/
theorem RootData.IsRoot.inAngle_fracBall (h : R.IsRoot u) {x : List ℤ × List ℤ}
    (hne : (R.eltBall x.2).neZero = true) :
    InAngle (R.fracBall x).argInterval (fracValue u x).arg := by
  have hd := (h.contains_eltBall x.2).ne_zero hne
  obtain ⟨r, hr, e⟩ := exists_div_eq (z := coeffValue u x.1) hd
  rw [fracValue, e, Complex.arg_real_mul _ hr]
  exact (h.contains_fracBall x).inAngle R.scale_pos

/-! ### Relations -/

/-- The test that `∑ e k * log (x k) + t * (2 π I)` vanishes. -/
def RootData.logTest (R : RootData) {m : ℕ} (x : Fin m → List ℤ × List ℤ) (e : Fin m → ℤ)
    (t : ℤ) : Bool :=
  decide (∀ k, (R.eltBall (x k).1).neZero = true ∧ (R.eltBall (x k).2).neZero = true) &&
  RootData.eqElt (R.prodFrac x e).1 (R.prodFrac x e).2 &&
  decide (-2 ^ (argPrecision + 1) <
      ∑ k, (scaleInterval (e k) (R.fracBall (x k)).argInterval).1 + t * 2 ^ (argPrecision + 1) ∧
    ∑ k, (scaleInterval (e k) (R.fracBall (x k)).argInterval).2 + t * 2 ^ (argPrecision + 1) <
      2 ^ (argPrecision + 1))

/-- A tested relation holds. -/
theorem RootData.IsRoot.sum_log_eq_zero (h : R.IsRoot u) {m : ℕ}
    {x : Fin m → List ℤ × List ℤ} {e : Fin m → ℤ} {t : ℤ} (ht : R.logTest x e t = true) :
    ∑ k, (e k : ℂ) * log (fracValue u (x k)) + (t : ℂ) * (2 * π * I) = 0 := by
  simp only [RootData.logTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hne, hprod⟩, hlo, hhi⟩ := ht
  set X := fun k => fracValue u (x k) with hX
  have hX0 : ∀ k, X k ≠ 0 := fun k => div_ne_zero
    ((h.contains_eltBall _).ne_zero (hne k).1) ((h.contains_eltBall _).ne_zero (hne k).2)
  set W : ℂ := ∑ k, (e k : ℂ) * log (X k) + (t : ℂ) * (2 * π * I) with hW
  show W = 0
  have hexp : exp W = 1 := by
    rw [hW, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_sum]
    simp only [exp_int_mul, exp_log, hX0, ne_eq, not_false_eq_true]
    have p := h.fracValue_prodFrac x e
    have he := RootData.coeffValue_eq_of_eqElt (u := u) hprod
    rw [← p, fracValue, he]
    refine div_self fun e0 => ?_
    rw [fracValue, e0, div_zero] at p
    exact (prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (hX0 k)) p.symm
  obtain ⟨j, hj⟩ := exp_eq_one_iff.1 hexp
  have hWm : W.im = j * (2 * π) := by
    rw [hj]
    simp
  have him : W.im = ∑ k, (e k : ℝ) * (X k).arg + (t : ℝ) * (2 * π) := by
    simp [hW, log_im, Complex.im_sum]
  obtain ⟨a1, c1⟩ := InAngle.sum univ fun k _ => (h.inAngle_fracBall (hne k).2).scale (e k)
  have hlo' := Int.cast_lt (R := ℝ).2 hlo
  have hhi' := Int.cast_lt (R := ℝ).2 hhi
  push_cast at hlo' hhi' a1 c1
  have e2 : (2 : ℝ) ^ (argPrecision + 1) = 2 * 2 ^ argPrecision := pow_succ' _ _
  rw [e2] at hlo' hhi'
  have hπ := Real.pi_pos
  have hp : (0 : ℝ) < 2 ^ argPrecision := by positivity
  have l1 := mul_lt_mul_of_pos_right hlo' hπ
  have l2 := mul_lt_mul_of_pos_right hhi' hπ
  have h1 : (-1 : ℝ) < j := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * π * 2 ^ argPrecision)]
  have h2 : (j : ℝ) < 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 2 * π * 2 ^ argPrecision)]
  obtain rfl : j = 0 := by
    have : -1 < j := by exact_mod_cast h1
    have : j < 1 := by exact_mod_cast h2
    omega
  rw [hj, Int.cast_zero, zero_mul]

end VolumeConjecture.Expansion
