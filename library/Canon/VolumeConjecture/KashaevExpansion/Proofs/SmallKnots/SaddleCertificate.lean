import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Expansion

/-!
# Certified saddles of potentials from roots of gluing equations

A saddle is given by its exponentials `E i = num i / den i` in a number field with a chosen root
and by integers that choose the logarithms: `z i = shift i + log (E i) / (2 π I)`.  The critical
equations say that integral combinations of logarithms vanish.  Exponentiated they are identities
in the field, checked exactly; the multiple of `2 π I` left open is zero, as rational bounds on
the arguments show.

## Main definitions

* `VolumeConjecture.Expansion.SaddleData`: the data, with `SaddleData.check` the tests.
* `VolumeConjecture.Expansion.SaddleData.point`: the saddle.

## Main results

* `VolumeConjecture.Expansion.SaddleData.mem_domain`
* `VolumeConjecture.Expansion.SaddleData.gradient_eq_zero`
* `VolumeConjecture.Expansion.SaddleData.im_point_mem`
* `VolumeConjecture.Expansion.SaddleData.exp_arg`
* `VolumeConjecture.Expansion.SaddleData.re_point_mem`
* `VolumeConjecture.Expansion.SaddleData.re_arg_mem`
-/

noncomputable section

open Complex Finset
open scoped Real
open Canon.FiveTwo (logTerm hasDerivAt_dilog)

namespace VolumeConjecture.Expansion

/-! ### The saddle -/

/-- Data for a saddle in `n` variables: the field, the exponentials as fractions, the integer
parts of the logarithms, and a multiple that clears the denominators of the phase. -/
structure SaddleData (n : ℕ) where
  /-- The field. -/
  root : RootData
  /-- The exponentials `exp (2 π I z i)`. -/
  expFrac : Fin n → List ℤ × List ℤ
  /-- The integers added to `log / (2 π I)`. -/
  shift : Fin n → ℤ
  /-- The multiple of the critical equations. -/
  clear : ℕ

namespace SaddleData

variable {n : ℕ} (C : SaddleData n) (D : DilogData n)

/-- The saddle. -/
def point (u : ℂ) (i : Fin n) : ℂ :=
  C.shift i + log (fracValue u (C.expFrac i)) / (2 * π * I)

/-- The exponential of the argument of a symbol. -/
def symbolFrac (j : Fin D.numTerms) : List ℤ × List ℤ :=
  C.root.prodFrac C.expFrac (D.term j).coeff

/-- One minus that exponential. -/
def oneSubFrac (j : Fin D.numTerms) : List ℤ × List ℤ :=
  RootData.oneSub (C.symbolFrac D j)

/-- The multiplicity of the logarithm of a symbol in an equation. -/
def symbolMult (i : Fin n) (j : Fin D.numTerms) : ℤ :=
  C.clear * (D.term j).sign * (D.term j).coeff i

/-- The multiplicity of the logarithm of an exponential in an equation. -/
def expMult (i k : Fin n) : ℚ :=
  C.clear * (D.quad i k + D.quad k i)

/-- The multiple of `2 π I` in an equation. -/
def turns (i : Fin n) : ℚ :=
  ∑ k, C.expMult D i k * C.shift k + C.clear * D.linN i

/-- The bounds on the real part of the argument of a symbol, in units of
`1 / 2 ^ (argPrecision + 1)`. -/
def strandInterval (j : Fin D.numTerms) : ℤ × ℤ :=
  ((∑ k, (D.term j).coeff k * C.shift k + (D.term j).atN) * 2 ^ (argPrecision + 1) +
      ∑ k, (scaleInterval ((D.term j).coeff k) (C.root.fracBall (C.expFrac k)).argInterval).1,
    (∑ k, (D.term j).coeff k * C.shift k + (D.term j).atN) * 2 ^ (argPrecision + 1) +
      ∑ k, (scaleInterval ((D.term j).coeff k) (C.root.fracBall (C.expFrac k)).argInterval).2)

/-- The test of one critical equation. -/
def equationTest (i : Fin n) : Bool :=
  decide ((C.turns D i).den = 1 ∧ ∀ k, (C.expMult D i k).den = 1) &&
  C.root.logTest (Fin.append (C.oneSubFrac D) C.expFrac)
    (Fin.append (C.symbolMult D i) fun k => (C.expMult D i k).num) (C.turns D i).num

/-- The test of the certificate. -/
def check : Bool :=
  decide (0 < C.clear) &&
  decide (∀ k, (C.root.eltBall (C.expFrac k).1).neZero = true ∧
    (C.root.eltBall (C.expFrac k).2).neZero = true) &&
  decide (∀ j, (C.root.eltBall (C.oneSubFrac D j).1).neZero = true ∧
    (C.root.eltBall (C.oneSubFrac D j).2).neZero = true ∧
    0 < (C.strandInterval D j).1 ∧ (C.strandInterval D j).2 < 2 ^ (argPrecision + 1)) &&
  decide (∀ i, C.equationTest D i = true)

variable {C D} {u : ℂ}

/-- The exponentials of the saddle. -/
theorem exp_point (hu : C.root.IsRoot u) (h : C.check D = true) (k : Fin n) :
    exp (2 * π * I * C.point u k) = fracValue u (C.expFrac k) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h.1.1.2 k
  rw [point, mul_add, exp_add, mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]),
    exp_log (show fracValue u (C.expFrac k) ≠ 0 from
      div_ne_zero ((hu.contains_eltBall _).ne_zero h1) ((hu.contains_eltBall _).ne_zero h2))]
  rw [show 2 * π * I * (C.shift k : ℂ) = (C.shift k : ℤ) * (2 * π * I) by ring,
    exp_int_mul_two_pi_mul_I, one_mul]

/-- The exponentials of the arguments of the symbols at the saddle. -/
theorem exp_arg (hu : C.root.IsRoot u) (h : C.check D = true) (j : Fin D.numTerms) :
    exp (2 * π * I * (D.term j).arg (C.point u)) = fracValue u (C.symbolFrac D j) := by
  rw [symbolFrac, hu.fracValue_prodFrac, DilogTerm.arg, mul_add, mul_sum, exp_add, exp_sum,
    show 2 * π * I * ((D.term j).atN : ℂ) = ((D.term j).atN : ℤ) * (2 * π * I) by ring,
    exp_int_mul_two_pi_mul_I, mul_one]
  refine prod_congr rfl fun k _ => ?_
  rw [mul_left_comm, exp_int_mul, exp_point hu h]

/-- The real parts of the saddle. -/
theorem re_point (k : Fin n) :
    (C.point u k).re = C.shift k + (fracValue u (C.expFrac k)).arg / (2 * π) := by
  have e : log (fracValue u (C.expFrac k)) / (2 * π * I) =
      -(log (fracValue u (C.expFrac k)) * I) / ((2 * π : ℝ) : ℂ) := by
    rw [← div_div, Complex.div_I]
    push_cast
    ring
  rw [point, e, Complex.add_re, Complex.intCast_re, Complex.div_ofReal_re]
  simp [log_im]

/-- Rational bounds on the real parts of the saddle. -/
theorem re_point_mem (hu : C.root.IsRoot u) (h : C.check D = true) (k : Fin n) :
    ((C.shift k * 2 ^ (argPrecision + 1) +
        (C.root.fracBall (C.expFrac k)).argInterval.1 : ℤ) : ℝ) / 2 ^ (argPrecision + 1) ≤
        (C.point u k).re ∧
      (C.point u k).re ≤ ((C.shift k * 2 ^ (argPrecision + 1) +
        (C.root.fracBall (C.expFrac k)).argInterval.2 : ℤ) : ℝ) / 2 ^ (argPrecision + 1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, b⟩ := hu.inAngle_fracBall (h.1.1.2 k).2
  have hπ := Real.pi_pos
  have e : (C.point u k).re * 2 ^ (argPrecision + 1) * π =
      C.shift k * 2 ^ (argPrecision + 1) * π +
        (fracValue u (C.expFrac k)).arg * 2 ^ argPrecision := by
    rw [re_point, pow_succ]
    field_simp
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> refine le_of_mul_le_mul_right ?_ hπ <;> rw [e] <;> push_cast <;> linarith

/-- The bounds on the real parts of the arguments of the symbols hold. -/
theorem re_arg_mem (hu : C.root.IsRoot u) (h : C.check D = true) (j : Fin D.numTerms) :
    ((C.strandInterval D j).1 : ℝ) ≤ ((D.term j).arg (C.point u)).re * 2 ^ (argPrecision + 1) ∧
      ((D.term j).arg (C.point u)).re * 2 ^ (argPrecision + 1) ≤ (C.strandInterval D j).2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨a, b⟩ := InAngle.sum univ fun k _ =>
    (hu.inAngle_fracBall (h.1.1.2 k).2).scale ((D.term j).coeff k)
  have e : ((D.term j).arg (C.point u)).re * 2 ^ (argPrecision + 1) =
      ((∑ k, (D.term j).coeff k * C.shift k + (D.term j).atN : ℤ) : ℝ) * 2 ^ (argPrecision + 1) +
        (∑ k, ((D.term j).coeff k : ℝ) * (fracValue u (C.expFrac k)).arg) * 2 ^ argPrecision / π :=
    by
    rw [show ((D.term j).arg (C.point u)).re =
      ((∑ k, (D.term j).coeff k * C.shift k + (D.term j).atN : ℤ) : ℝ) +
        (∑ k, ((D.term j).coeff k : ℝ) * (fracValue u (C.expFrac k)).arg) / (2 * π) by
      simp only [DilogTerm.arg, add_re, re_sum, mul_re, intCast_re, intCast_im, zero_mul, sub_zero,
        re_point, mul_add, sum_add_distrib, sum_div, mul_div_assoc]
      push_cast
      ring]
    field_simp
    ring
  rw [← le_div_iff₀ Real.pi_pos] at a
  rw [← div_le_iff₀ Real.pi_pos] at b
  rw [e, strandInterval]
  push_cast at a b ⊢
  constructor <;> linarith

/-- The arguments of the symbols at the saddle lie in the strip. -/
theorem mem_domain (hu : C.root.IsRoot u) (h : C.check D = true) : C.point u ∈ D.domain := by
  intro j
  obtain ⟨a, b⟩ := re_arg_mem hu h j
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, -, hlo, hhi⟩ := h.1.2 j
  have hlo' : (0 : ℝ) < _ := Int.cast_pos.2 hlo
  have hhi' := Int.cast_lt (R := ℝ).2 hhi
  push_cast at hhi'
  have hP : (0 : ℝ) < 2 ^ (argPrecision + 1) := by positivity
  exact ⟨pos_of_mul_pos_left (hlo'.trans_le a) hP.le, by nlinarith⟩

/-- The equation of the variable `i`, times the clearing multiple, as logarithms. -/
theorem clear_mul_lineDeriv (hu : C.root.IsRoot u) (h : C.check D = true) (i : Fin n) :
    (C.clear : ℂ) * D.lineDeriv (C.point u) (Pi.single i 1) =
      ∑ j, (C.symbolMult D i j : ℂ) * log (fracValue u (C.oneSubFrac D j)) +
        ∑ k, (C.expMult D i k : ℂ) * log (fracValue u (C.expFrac k)) +
        (C.turns D i : ℂ) * (2 * π * I) := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  have hlog : ∀ j, logTerm ((D.term j).arg (C.point u)) =
      log (fracValue u (C.oneSubFrac D j)) := fun j => by
    rw [logTerm, exp_arg hu h]
    congr 1
    have hne : coeffValue u (C.symbolFrac D j).2 ≠ 0 :=
      (hu.contains_eltBall _).ne_zero (h'.1.2 j).2.1
    rw [oneSubFrac, fracValue_oneSub hne]
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hz : ∀ k, 2 * π * I * C.point u k =
      C.shift k * (2 * π * I) + log (fracValue u (C.expFrac k)) := fun k => by
    rw [point, mul_add, mul_div_cancel₀ _ h2πI, mul_comm]
  have hlin : ∑ k, (D.linN k : ℂ) * (Pi.single i 1 : Fin n → ℂ) k = (D.linN i : ℂ) := by
    simp [Pi.single_apply]
  have hquad : ∑ a, ∑ b, (D.quad a b : ℂ) *
      (C.point u a * (Pi.single i 1 : Fin n → ℂ) b +
        (Pi.single i 1 : Fin n → ℂ) a * C.point u b) =
      ∑ k, ((D.quad i k : ℂ) + D.quad k i) * C.point u k := by
    simp only [mul_add, add_mul, sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [sum_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
      simp
    · refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
      simp
  have hsym : ∀ j, ∑ k, ((D.term j).coeff k : ℂ) * (Pi.single i 1 : Fin n → ℂ) k =
      ((D.term j).coeff i : ℂ) := fun j => by simp [Pi.single_apply]
  have hcast : (C.turns D i : ℂ) = (C.clear : ℂ) * ∑ k, ((D.quad i k : ℂ) + D.quad k i) *
      (C.shift k : ℂ) + C.clear * (D.linN i : ℂ) := by
    simp [turns, expMult, mul_sum, mul_assoc]
  simp only [DilogData.lineDeriv, hlin, hquad, hsym, hlog, hcast, symbolMult, expMult]
  push_cast
  simp only [mul_add, add_mul, mul_sum, sum_mul, add_assoc]
  congr 1
  · exact sum_congr rfl fun j _ => by ring
  · rw [← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      linear_combination ((C.clear : ℂ) * ((D.quad i k : ℂ) + D.quad k i)) * hz k
    · ring

/-- The critical equation of the variable `i`. -/
theorem lineDeriv_single_eq_zero (hu : C.root.IsRoot u) (h : C.check D = true) (i : Fin n) :
    D.lineDeriv (C.point u) (Pi.single i 1) = 0 := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hclear, -⟩, -⟩, heq⟩ := h'
  have ht := heq i
  simp only [equationTest, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hturn, hden⟩, hlog⟩ := ht
  refine (mul_eq_zero.1 ?_).resolve_left (Nat.cast_ne_zero.2 hclear.ne')
  rw [clear_mul_lineDeriv hu h]
  have hm : ∀ k, (C.expMult D i k : ℂ) = ((C.expMult D i k).num : ℂ) := fun k => by
    conv_lhs => rw [← Rat.coe_int_num_of_den_eq_one (hden k)]
    rw [Rat.cast_intCast]
  have htu : (C.turns D i : ℂ) = ((C.turns D i).num : ℂ) := by
    conv_lhs => rw [← Rat.coe_int_num_of_den_eq_one hturn]
    rw [Rat.cast_intCast]
  simpa [hm, htu, Fin.sum_univ_add] using hu.sum_log_eq_zero hlog

/-- The gradient vanishes at the saddle, written by its real and imaginary parts. -/
theorem gradient_eq_zero (hu : C.root.IsRoot u) (h : C.check D = true) (i : Fin n) :
    D.gradient (complexPoint (fun k => (C.point u k).re) fun k => (C.point u k).im) i = 0 := by
  rw [show (complexPoint (fun k => (C.point u k).re) fun k => (C.point u k).im) = C.point u from
    funext fun k => by simp [Complex.re_add_im]]
  have e := D.lineDeriv_eq_sum (C.point u) (Pi.single i 1)
  rw [lineDeriv_single_eq_zero hu h] at e
  simpa [Pi.single_apply] using e.symm

/-- A rational lower bound of `4 π a / 2 ^ 20`, times `10 ^ 6 * 2 ^ 20`. -/
def lowFourPi (a : ℤ) : ℤ :=
  if 0 ≤ a then 4 * a * 3141592 else 4 * a * 3141593

/-- A lower bound, times `2 ^ 80`, of the exponential of `4 π a / 2 ^ 20`, by fourteen squarings of
`1 + x / 2 ^ 14`. -/
def lowExp (a : ℤ) : ℕ :=
  (fun x : ℕ => x * x / 2 ^ 80)^[14] (2 ^ 80 + lowFourPi a * 2 ^ 46 / 10 ^ 6).toNat

/-- An upper bound of the squared modulus of a list, in the unit of the balls. -/
def normSqUpper (p : List ℤ) : ℕ :=
  let b := (C.root.eltBall p).mul C.root.scale (C.root.eltBall p).star
  (b.re + b.rad).toNat

/-- A lower bound of the squared modulus of a list, in the unit of the balls. -/
def normSqLower (p : List ℤ) : ℕ :=
  let b := (C.root.eltBall p).mul C.root.scale (C.root.eltBall p).star
  (b.re - b.rad).toNat

variable (C) in
/-- The test of bounds, in units of `2 ^ (-20)`, on the imaginary part of a coordinate. -/
def checkIm (k : Fin n) (J : ℤ × ℤ) : Bool :=
  decide (C.normSqUpper (C.expFrac k).1 * 2 ^ 80 ≤
      lowExp (-J.1) * C.normSqLower (C.expFrac k).2 ∧
    C.normSqUpper (C.expFrac k).2 * 2 ^ 80 ≤ lowExp J.2 * C.normSqLower (C.expFrac k).1 ∧
    0 < C.normSqLower (C.expFrac k).1 ∧ 0 < C.normSqLower (C.expFrac k).2)

/-- The lower bound of the exponential holds. -/
theorem lowExp_le (a : ℤ) : (lowExp a : ℝ) / 2 ^ 80 ≤ Real.exp (4 * π * a / 2 ^ 20) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have harg : (lowFourPi a : ℝ) / (10 ^ 6 * 2 ^ 20) ≤ 4 * π * a / 2 ^ 20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), lowFourPi]
    split_ifs with ha
    · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
      push_cast
      nlinarith
    · have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge ha
      push_cast
      nlinarith
  refine le_trans ?_ (Real.exp_le_exp.2 harg)
  set y := (lowFourPi a : ℝ) / (10 ^ 6 * 2 ^ 20) with hy
  set x₀ := (2 ^ 80 + lowFourPi a * 2 ^ 46 / 10 ^ 6).toNat with hx₀
  have hbase : (x₀ : ℝ) / 2 ^ 80 ≤ Real.exp (y / 2 ^ 14) := by
    rcases le_total (2 ^ 80 + lowFourPi a * 2 ^ 46 / 10 ^ 6) 0 with h | h
    · rw [hx₀, Int.toNat_of_nonpos h]
      simpa using Real.exp_nonneg _
    · refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by positivity), hy]
      have e : ((x₀ : ℤ) : ℝ) = 2 ^ 80 + ((lowFourPi a * 2 ^ 46 / 10 ^ 6 : ℤ) : ℝ) := by
        rw [hx₀, Int.toNat_of_nonneg h, Int.cast_add]
        norm_num
      rw [Int.cast_natCast] at e
      have hd : (((lowFourPi a * 2 ^ 46 / 10 ^ 6 : ℤ)) : ℝ) * 10 ^ 6 ≤
          (lowFourPi a : ℝ) * 2 ^ 46 := by
        exact_mod_cast Int.ediv_mul_le _ (by norm_num)
      rw [e]
      field_simp
      nlinarith
  have key : ∀ m : ℕ, (((fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ : ℕ) : ℝ) / 2 ^ 80 ≤
      Real.exp (y / 2 ^ 14 * 2 ^ m) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      rw [Function.iterate_succ_apply', show y / 2 ^ 14 * 2 ^ (m + 1) =
        y / 2 ^ 14 * 2 ^ m + y / 2 ^ 14 * 2 ^ m by ring, Real.exp_add]
      refine le_trans ?_ (mul_le_mul ih ih (by positivity) (Real.exp_nonneg _))
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := Nat.div_mul_le_self
        ((fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ * (fun x : ℕ => x * x / 2 ^ 80)^[m] x₀) (2 ^ 80)
      have h' : (((fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ *
          (fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ / 2 ^ 80 : ℕ) : ℝ) * 2 ^ 80 ≤
          (((fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ : ℕ) : ℝ) *
            (((fun x : ℕ => x * x / 2 ^ 80)^[m] x₀ : ℕ) : ℝ) := by exact_mod_cast h
      nlinarith
  have := key 14
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- The bounds of squared moduli hold. -/
theorem normSq_bounds (hu : C.root.IsRoot u) (p : List ℤ) :
    Complex.normSq (coeffValue u p) * C.root.scale ≤ (C.normSqUpper p : ℝ) ∧
      (C.normSqLower p : ℝ) ≤ Complex.normSq (coeffValue u p) * C.root.scale := by
  set b := (C.root.eltBall p).mul C.root.scale (C.root.eltBall p).star with hb
  have hc : b.Contains C.root.scale (coeffValue u p * starRingEnd ℂ (coeffValue u p)) :=
    (hu.contains_eltBall p).mul C.root.scale_pos (hu.contains_eltBall p).star
  have h := abs_le.1 hc.abs_re_im.1
  rw [Complex.mul_conj, Complex.ofReal_re] at h
  simp only [normSqUpper, normSqLower, ← hb]
  have h0 : 0 ≤ Complex.normSq (coeffValue u p) * C.root.scale :=
    mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
  constructor
  · have e : ((b.re + (b.rad : ℤ) : ℤ) : ℝ) ≤ ((b.re + (b.rad : ℤ)).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast at e
    linarith
  · rcases le_total (b.re - (b.rad : ℤ)) 0 with h' | h'
    · simpa [Int.toNat_of_nonpos h'] using h0
    · have e : ((b.re - (b.rad : ℤ)).toNat : ℝ) = ((b.re - (b.rad : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h'
      push_cast at e
      linarith

/-- Checked bounds on the imaginary parts of the saddle hold. -/
theorem im_point_mem (hu : C.root.IsRoot u) {k : Fin n} {J : ℤ × ℤ}
    (h : C.checkIm k J = true) :
    (J.1 : ℝ) / 2 ^ 20 ≤ (C.point u k).im ∧ (C.point u k).im ≤ (J.2 : ℝ) / 2 ^ 20 := by
  obtain ⟨hup, hdown, hn0, hd0⟩ := of_decide_eq_true h
  obtain ⟨nu, nl⟩ := normSq_bounds hu (C.expFrac k).1
  obtain ⟨du, dl⟩ := normSq_bounds hu (C.expFrac k).2
  set P := Complex.normSq (coeffValue u (C.expFrac k).1)
  set Q := Complex.normSq (coeffValue u (C.expFrac k).2)
  have hS : (0 : ℝ) < C.root.scale := Nat.cast_pos.2 C.root.scale_pos
  have hP : 0 < P := pos_of_mul_pos_left ((Nat.cast_pos.2 hn0).trans_le nl) hS.le
  have hQ : 0 < Q := pos_of_mul_pos_left ((Nat.cast_pos.2 hd0).trans_le dl) hS.le
  have him : (C.point u k).im = -Real.log (P / Q) / (4 * π) := by
    have e : log (fracValue u (C.expFrac k)) / (2 * π * I) =
        -(log (fracValue u (C.expFrac k)) * Complex.I) / ((2 * π : ℝ) : ℂ) := by
      rw [← div_div, Complex.div_I]
      push_cast
      ring
    rw [point, e, Complex.add_im, Complex.intCast_im, zero_add, Complex.div_ofReal_im]
    simp only [neg_im, mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, log_re,
      fracValue, norm_div]
    rw [show P / Q = (‖coeffValue u (C.expFrac k).1‖ / ‖coeffValue u (C.expFrac k).2‖) ^ 2 by
      rw [div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq], Real.log_pow]
    push_cast
    ring
  have h80 : (0 : ℝ) < 2 ^ 80 := by positivity
  have hup' : P * 2 ^ 80 ≤ lowExp (-J.1) * Q := by
    refine le_of_mul_le_mul_right ?_ hS
    have : (C.normSqUpper (C.expFrac k).1 : ℝ) * 2 ^ 80 ≤
        (lowExp (-J.1) : ℝ) * C.normSqLower (C.expFrac k).2 := by exact_mod_cast hup
    nlinarith [mul_le_mul_of_nonneg_left dl (Nat.cast_nonneg (α := ℝ) (lowExp (-J.1))),
      mul_le_mul_of_nonneg_right nu h80.le]
  have hdown' : Q * 2 ^ 80 ≤ lowExp J.2 * P := by
    refine le_of_mul_le_mul_right ?_ hS
    have : (C.normSqUpper (C.expFrac k).2 : ℝ) * 2 ^ 80 ≤
        (lowExp J.2 : ℝ) * C.normSqLower (C.expFrac k).1 := by exact_mod_cast hdown
    nlinarith [mul_le_mul_of_nonneg_left nl (Nat.cast_nonneg (α := ℝ) (lowExp J.2)),
      mul_le_mul_of_nonneg_right du h80.le]
  have hlog : ∀ (x y : ℝ) (a : ℤ), 0 < x → 0 < y → x * 2 ^ 80 ≤ lowExp a * y →
      Real.log (x / y) ≤ 4 * π * a / 2 ^ 20 := fun x y a hx hy hle => by
    rw [Real.log_le_iff_le_exp (div_pos hx hy)]
    refine le_trans ?_ (lowExp_le a)
    rw [div_le_div_iff₀ hy h80]
    exact hle
  have l1 := hlog P Q (-J.1) hP hQ hup'
  have l2 := hlog Q P J.2 hQ hP hdown'
  rw [show Q / P = (P / Q)⁻¹ by rw [inv_div], Real.log_inv] at l2
  have hπ := Real.pi_pos
  rw [him]
  push_cast at l1
  constructor
  · rw [le_div_iff₀ (by positivity)]
    rw [mul_neg, neg_div] at l1
    calc (J.1 : ℝ) / 2 ^ 20 * (4 * π) = 4 * π * (J.1 : ℝ) / 2 ^ 20 := by ring
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ (by positivity)]
    calc -Real.log (P / Q) ≤ 4 * π * (J.2 : ℝ) / 2 ^ 20 := l2
      _ = _ := by ring

end SaddleData

end VolumeConjecture.Expansion
