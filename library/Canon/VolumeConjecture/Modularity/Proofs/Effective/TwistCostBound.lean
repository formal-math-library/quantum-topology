import Canon.VolumeConjecture.Modularity.Proofs.Effective.RationalBounds
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogTaylor
import Canon.VolumeConjecture.Modularity.Proofs.Effective.TwistPrefactor
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.BoxBounds

/-!
# A rational bound of the cost of a summand of the twist

At a saddle known up to integer boxes the logarithms, sines and exponentials in `twistCost` are
replaced by rational intervals.  The bound is computed from the boxes and the data alone, so that a
certificate can compare it with rational numbers.

## Main definitions

* `VolumeConjecture.ModularityAux.twistCostUpper`: the bound; `twistCostValid`: its conditions.

## Main results

* `VolumeConjecture.ModularityAux.twistCost_one_le`: the bound holds.
-/

noncomputable section

open Finset VolumeConjecture.Expansion VolumeConjecture.Expansion.GridTable
open scoped Real

namespace VolumeConjecture.ModularityAux

/-- An upper bound of `k x` for `x` in an interval. -/
def scaleUpper (k : ℚ) (I : ℚ × ℚ) : ℚ := max (k * I.1) (k * I.2)

theorem le_scaleUpper {k : ℚ} {I : ℚ × ℚ} {x : ℝ} (h : Between I x) :
    (k : ℝ) * x ≤ scaleUpper k I := by
  rw [scaleUpper, Rat.cast_max]
  push_cast
  rcases le_total 0 (k : ℝ) with hk | hk
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hk)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hk)

/-- A rational number that is at least twice every sine of `π t` near `t = a`. -/
def doubleSineUpper (a : ℚ × ℚ) : ℚ := 2 * (sinPiUpper a.1 + piUpper * (a.2 - a.1))

/-- A rational number that is at most twice every sine of `π t` for `t` in the interval. -/
def doubleSineLower (a : ℚ × ℚ) : ℚ := 2 * min (sinPiLower a.1) (sinPiLower a.2)

theorem doubleSine_mem {a : ℚ × ℚ} {t : ℝ} (h0 : 0 ≤ a.1) (h1 : a.2 ≤ 1) (ht : Between a t) :
    (doubleSineLower a : ℝ) ≤ 2 * Real.sin (π * t) ∧
      2 * Real.sin (π * t) ≤ doubleSineUpper a := by
  have h01 : a.1 ≤ a.2 := by exact_mod_cast ht.1.trans ht.2
  constructor
  · have hlo := sinPiLower_le h0 (h01.trans h1)
    have hhi := sinPiLower_le (h0.trans h01) h1
    rw [doubleSineLower]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact le_sin_pi_of_mem (by exact_mod_cast h0) (by exact_mod_cast h1)
      ((min_le_left _ _).trans hlo) ((min_le_right _ _).trans hhi) ht
  · have hlo := le_sinPiUpper h0 (h01.trans h1)
    have hd : |Real.sin (π * t) - Real.sin (π * a.1)| ≤ (piUpper : ℝ) * (a.2 - a.1) := by
      refine (Real.abs_sin_sub_sin_le _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (sub_nonneg.2 ht.1)]
      exact mul_le_mul between_pi.2 (by linarith [ht.2]) (sub_nonneg.2 ht.1)
        (Real.pi_pos.le.trans between_pi.2)
    rw [doubleSineUpper]
    push_cast
    linarith [(abs_le.1 hd).2]

/-- Bounds of `log (2 sin (π t))` on an interval. -/
def logSineBounds (a : ℚ × ℚ) : ℚ × ℚ :=
  ((logBounds 12 (doubleSineLower a)).1, (logBounds 12 (doubleSineUpper a)).2)

/-- Bounds of `log (2 ‖sin (π A)‖)` for a real part in the interval and `|Im A| ≤ β`. -/
def logNormSineBounds (a : ℚ × ℚ) (β : ℚ) : ℚ × ℚ :=
  ((logBounds 12 (doubleSineLower a)).1,
    (logBounds 12 (doubleSineUpper a + 2 * (expUpper (piUpper * β) - 1))).2)

theorem logSine_mem {a : ℚ × ℚ} {t : ℝ} (h0 : 0 ≤ a.1) (h1 : a.2 ≤ 1) (ht : Between a t)
    (hs : 0 < doubleSineLower a) : Between (logSineBounds a) (Real.log (2 * Real.sin (π * t))) := by
  obtain ⟨hl, hu⟩ := doubleSine_mem h0 h1 ht
  have hs' : (0 : ℝ) < doubleSineLower a := Rat.cast_pos.2 hs
  have hu' : 0 < doubleSineUpper a := Rat.cast_pos.1 (hs'.trans_le (hl.trans hu))
  exact ⟨(between_logBounds 12 hs).1.trans (Real.log_le_log hs' hl),
    (Real.log_le_log (hs'.trans_le hl) hu).trans (between_logBounds 12 hu').2⟩

/-- The modulus of the sine against the sine of the real part. -/
theorem norm_sin_pi_mul_le (A : ℂ) (h : 0 ≤ Real.sin (π * A.re)) :
    ‖Complex.sin (π * A)‖ ≤ Real.sin (π * A.re) + (Real.exp (π * |A.im|) - 1) := by
  set x := π * |A.im| with hx
  have hx0 : 0 ≤ x := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have h1 : Real.sinh x ≤ Real.exp x - 1 := by
    rw [Real.sinh_eq]
    nlinarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]
  have hsq : Real.sinh (π * A.im) ^ 2 = Real.sinh x ^ 2 := by
    rcases abs_choice A.im with e | e <;> rw [hx, e]
    rw [mul_neg, Real.sinh_neg, neg_sq]
  have h0 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx0
  refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
  rw [norm_sin_pi_mul_sq, hsq]
  nlinarith [pow_le_pow_left₀ h0 h1 2, mul_nonneg h (h0.trans h1)]

theorem logNormSine_mem {a : ℚ × ℚ} {A : ℂ} {β : ℚ} (h0 : 0 ≤ a.1) (h1 : a.2 ≤ 1)
    (ht : Between a A.re) (hβ : |A.im| ≤ β) (hs : 0 < doubleSineLower a) :
    Between (logNormSineBounds a β) (Real.log (2 * ‖Complex.sin (π * A)‖)) ∧
      Real.log (2 * Real.sin (π * A.re)) ≤ Real.log (2 * ‖Complex.sin (π * A)‖) := by
  obtain ⟨hl, hu⟩ := doubleSine_mem h0 h1 ht
  have hs' : (0 : ℝ) < doubleSineLower a := Rat.cast_pos.2 hs
  have hsin : 0 ≤ Real.sin (π * A.re) := by linarith
  have hlow : Real.sin (π * A.re) ≤ ‖Complex.sin (π * A)‖ := by
    refine le_trans ?_ (abs_sin_re_le_norm_sin _)
    simpa using le_abs_self (Real.sin (π * A.re))
  have hup : 2 * ‖Complex.sin (π * A)‖ ≤
      ((doubleSineUpper a + 2 * (expUpper (piUpper * β) - 1) : ℚ) : ℝ) := by
    have he : Real.exp (π * |A.im|) ≤ (expUpper (piUpper * β) : ℝ) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_expUpper _)
      push_cast
      exact mul_le_mul between_pi.2 hβ (abs_nonneg _) (Real.pi_pos.le.trans between_pi.2)
    push_cast
    linarith [norm_sin_pi_mul_le A hsin]
  have hlog : Real.log (2 * Real.sin (π * A.re)) ≤ Real.log (2 * ‖Complex.sin (π * A)‖) :=
    Real.log_le_log (hs'.trans_le hl) (by linarith)
  refine ⟨⟨((between_logBounds 12 hs).1.trans (Real.log_le_log hs' hl)).trans hlog, ?_⟩, hlog⟩
  have hpos : 0 < 2 * ‖Complex.sin (π * A)‖ := by linarith
  exact (Real.log_le_log hpos hup).trans
    (between_logBounds 12 (Rat.cast_pos.1 (hpos.trans_le hup))).2

/-- Bounds of `endpointValue` on a positive interval. -/
def endpointBounds (t : ℚ × ℚ) : ℚ × ℚ :=
  let I := (1 - (logBounds 12 (2 * piUpper * t.2)).2, 1 - (logBounds 12 (2 * piLower * t.1)).1)
  (min (t.1 * I.1) (t.2 * I.1), scaleUpper I.2 t)

theorem endpointValue_mem {t : ℚ × ℚ} {x : ℝ} (h0 : 0 < t.1) (hx : Between t x) :
    Between (endpointBounds t) (endpointValue x) := by
  have ht : (0 : ℝ) < t.1 := Rat.cast_pos.2 h0
  have hx0 : 0 < x := ht.trans_le hx.1
  obtain ⟨hπl, hπu⟩ := between_pi
  simp only at hπl hπu
  have hl0 : (0 : ℝ) < piLower := Rat.cast_pos.2 (by norm_num [piLower])
  have hlo : 0 < 2 * piLower * t.1 := mul_pos (by norm_num [piLower]) h0
  have hhi : 0 < 2 * piUpper * t.2 :=
    mul_pos (by norm_num [piUpper]) (Rat.cast_pos.1 (hx0.trans_le hx.2))
  have l1 : ((logBounds 12 (2 * piLower * t.1)).1 : ℝ) ≤ Real.log (2 * π * |x|) := by
    refine (between_logBounds 12 hlo).1.trans (Real.log_le_log (Rat.cast_pos.2 hlo) ?_)
    rw [abs_of_pos hx0]
    push_cast
    exact mul_le_mul (by linarith) hx.1 ht.le (by positivity)
  have l2 : Real.log (2 * π * |x|) ≤ ((logBounds 12 (2 * piUpper * t.2)).2 : ℝ) := by
    refine (Real.log_le_log (by positivity) ?_).trans (between_logBounds 12 hhi).2
    rw [abs_of_pos hx0]
    push_cast
    exact mul_le_mul (by linarith) hx.2 hx0.le (by linarith [Real.pi_pos])
  rw [endpointValue]
  simp only [endpointBounds, Between]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left l2 1) hx0.le)
    push_cast
    rcases le_total 0 (1 - ((logBounds 12 (2 * piUpper * t.2)).2 : ℝ)) with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 h)
  · refine (mul_le_mul_of_nonneg_left (sub_le_sub_left l1 1) hx0.le).trans ?_
    rw [mul_comm]
    have h := le_scaleUpper (k := 1 - (logBounds 12 (2 * piLower * t.1)).1) hx
    push_cast at h
    exact h

/-- Bounds of `lastDefect` on an interval off `1/2`. -/
def defectBounds (a : ℚ × ℚ) : ℚ × ℚ :=
  let P := endpointBounds (a.1 + 1 / 2, a.2 + 1 / 2)
  let Q := if a.2 < 1 / 2 then
      (-(endpointBounds (1 / 2 - a.2, 1 / 2 - a.1)).2, -(endpointBounds (1 / 2 - a.2, 1 / 2 - a.1)).1)
    else endpointBounds (a.1 - 1 / 2, a.2 - 1 / 2)
  ((logBounds 12 (2 * piLower * a.1)).1 + P.1 - Q.2,
    (logBounds 12 (2 * piUpper * a.2)).2 + P.2 - Q.1)

theorem lastDefect_mem {a : ℚ × ℚ} {x : ℝ} (h0 : 0 < a.1) (hhalf : a.2 < 1 / 2 ∨ 1 / 2 < a.1)
    (hx : Between a x) : Between (defectBounds a) (lastDefect x) := by
  have ha : (0 : ℝ) < a.1 := Rat.cast_pos.2 h0
  have hx0 : 0 < x := ha.trans_le hx.1
  have hP := endpointValue_mem (t := (a.1 + 1 / 2, a.2 + 1 / 2)) (x := x + 1 / 2) (by linarith)
    ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  obtain ⟨hπl, hπu⟩ := between_pi
  simp only at hπl hπu
  have hlo : 0 < 2 * piLower * a.1 := mul_pos (by norm_num [piLower]) h0
  have hhi : 0 < 2 * piUpper * a.2 :=
    mul_pos (by norm_num [piUpper]) (Rat.cast_pos.1 (hx0.trans_le hx.2))
  have l1 : ((logBounds 12 (2 * piLower * a.1)).1 : ℝ) ≤ Real.log (2 * π * x) := by
    refine (between_logBounds 12 hlo).1.trans (Real.log_le_log (Rat.cast_pos.2 hlo) ?_)
    push_cast
    exact mul_le_mul (by linarith) hx.1 ha.le (by positivity)
  have l2 : Real.log (2 * π * x) ≤ ((logBounds 12 (2 * piUpper * a.2)).2 : ℝ) := by
    refine (Real.log_le_log (by positivity) ?_).trans (between_logBounds 12 hhi).2
    push_cast
    exact mul_le_mul (by linarith) hx.2 hx0.le (by linarith [Real.pi_pos])
  simp only [lastDefect, defectBounds, Between]
  split_ifs with h
  · have hQ := endpointValue_mem (t := (1 / 2 - a.2, 1 / 2 - a.1)) (x := 1 / 2 - x)
      (sub_pos.2 h) ⟨by push_cast; linarith [hx.2], by push_cast; linarith [hx.1]⟩
    have e : endpointValue (x - 1 / 2) = -endpointValue (1 / 2 - x) := by
      rw [endpointValue, endpointValue, abs_sub_comm]; ring
    push_cast
    constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]
  · have hQ := endpointValue_mem (t := (a.1 - 1 / 2, a.2 - 1 / 2)) (x := x - 1 / 2)
      (sub_pos.2 (hhalf.resolve_left h)) ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    push_cast
    constructor <;> linarith [hP.1, hP.2, hQ.1, hQ.2]

/-- Bounds of `cycleUpper` and of `cycleLower`. -/
def cycleBounds (a : ℚ × ℚ) (β : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let d := ((logSineBounds a).1 - (defectBounds a).2, (logSineBounds a).2 - (defectBounds a).1)
  ((max (piLower / 10) (d.1 + 1 / 100),
      max (piUpper / 10) (d.2 + 1 / 100) + ((logNormSineBounds a β).2 - (logSineBounds a).1)),
    (min (-(piUpper / 10)) (d.1 - 1 / 100), min (-(piLower / 10)) (d.2 - 1 / 100)))

/-- The conditions of the bounds at one argument. -/
def argValid (a : ℚ × ℚ) : Bool :=
  decide (0 < a.1) && decide (a.2 < 1) && decide (a.2 < 1 / 2 ∨ 1 / 2 < a.1) &&
    decide (0 < doubleSineLower a)

theorem cycle_mem {a : ℚ × ℚ} {β : ℚ} {A : ℂ} (hv : argValid a = true) (ha : Between a A.re)
    (hβ : |A.im| ≤ β) : Between (cycleBounds a β).1 (cycleUpper A) ∧
      Between (cycleBounds a β).2 (cycleLower A) := by
  simp only [argValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨h0, h1⟩, hhalf⟩, hs⟩ := hv
  obtain ⟨s1, s2⟩ := logSine_mem h0.le h1.le ha hs
  obtain ⟨⟨n1, n2⟩, hn⟩ := logNormSine_mem h0.le h1.le ha hβ hs
  obtain ⟨d1, d2⟩ := lastDefect_mem h0 hhalf ha
  obtain ⟨p1, p2⟩ := between_pi
  simp only at p1 p2
  simp only [cycleBounds, cycleUpper, cycleLower, Between]
  push_cast
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (le_add_of_nonneg_right (sub_nonneg.2 hn))
    exact max_le_max (by linarith) (by linarith)
  · refine add_le_add (max_le_max (by linarith) (by linarith)) (by linarith)
  · exact min_le_min (by linarith) (by linarith)
  · exact min_le_min (by linarith) (by linarith)

variable {n : ℕ}

/-- The sum of `|shift|` weights of one symbol at level one. -/
def slackOneUpper (T : DilogTerm n) : ℚ :=
  let σ : ℚ := (2 * T.offset + 1 - ∑ i, T.coeff i : ℤ) / 2
  |(T.sign : ℚ)| * (piUpper / 20) + max (T.sign * σ) 0 * (6931471808 / 10000000000) +
    max (-(T.sign * σ)) 0

theorem slack_one_le (T : DilogTerm n) : T.slack 1 ≤ slackOneUpper T := by
  set m : ℤ := 2 * T.offset + 1 - ∑ i, T.coeff i with hm
  have hσ : T.shift.re = (m : ℝ) / 2 := by simp [DilogTerm.shift, hm]
  have hπ : |(T.sign : ℝ)| * (π / 20) ≤ |(T.sign : ℝ)| * ((piUpper : ℝ) / 20) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right between_pi.2 (by norm_num)) (abs_nonneg _)
  have hmR : (m : ℝ) = 2 * T.offset + 1 - ∑ i, (T.coeff i : ℝ) := by simp [hm]
  simp only [DilogTerm.slack, slackOneUpper, hσ]
  push_cast
  rw [← hmR]
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h]
  · have h' := le_of_lt (not_le.1 h)
    rw [max_eq_right h', max_eq_left (neg_nonneg.2 h')]
    have hm0 : m ≠ 0 := fun e => h (by simp [e])
    have hlog : Real.log ((1 : ℕ) / (2 * |(m : ℝ) / 2|)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ?_
      rw [abs_div, abs_two, Nat.cast_one, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨neg_nonneg.2 h', hlog⟩)]

/-- The interval of an argument of the saddle. -/
def argInterval (T : DilogTerm n) (re : IntBox) : ℚ × ℚ :=
  ((T.atN + lowerForm T.coeff re / 2 ^ 17 : ℚ), (T.atN + upperForm T.coeff re / 2 ^ 17 : ℚ))

/-- The bound of the height of an argument of the saddle. -/
def dirAbs (T : DilogTerm n) (im : IntBox) : ℚ :=
  max (-(lowerForm T.coeff im : ℚ) / 2 ^ 20) ((upperForm T.coeff im : ℚ) / 2 ^ 20)

theorem argInterval_mem (T : DilogTerm n) {re : IntBox} {x : Fin n → ℝ} (h : re.Mem (2 ^ 17) x) :
    Between (argInterval T re) (T.realArg x) := by
  obtain ⟨h1, h2⟩ := linearForm_mem (c := T.coeff) h
  simp only [← mul_assoc, ← Finset.sum_mul] at h1 h2
  simp only [argInterval, Between, DilogTerm.realArg]
  push_cast
  rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 17)] at h1
  rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 17)] at h2
  constructor <;> linarith

theorem abs_dir_le (T : DilogTerm n) {im : IntBox} {v : Fin n → ℝ} (h : im.Mem (2 ^ 20) v) :
    |T.dir v| ≤ dirAbs T im := by
  obtain ⟨h1, h2⟩ := linearForm_mem (c := T.coeff) h
  simp only [← mul_assoc, ← Finset.sum_mul] at h1 h2
  rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)] at h1
  rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)] at h2
  simp only [dirAbs, DilogTerm.dir]
  push_cast
  rw [abs_le']
  exact ⟨le_max_of_le_right h2, le_max_of_le_left (by rw [neg_div]; linarith)⟩

/-- The bound of `twistSlack` and `prefactorSlack` of one symbol. -/
def termCostUpper (T : DilogTerm n) (a : ℚ × ℚ) (β : ℚ) : ℚ :=
  let s : ℚ := T.sign
  let L := logNormSineBounds a β
  let K := cycleBounds a β
  let up : ℚ := (∑ i, max (T.coeff i) 0 : ℤ)
  let down : ℚ := (∑ i, max (-T.coeff i) 0 : ℤ)
  let cyc := max (scaleUpper s K.1) (scaleUpper s K.2)
  max (scaleUpper (s * if T.offset = T.atN then max (up - 1) 0 else up) L)
      (scaleUpper (-(s * down)) L) +
    (if T.offset = T.atN then cyc else |s| * (K.1.2 - K.2.1)) +
    (scaleUpper (s * (T.atN + if T.offset < T.atN then (-1 : ℚ) else 0)) L +
      |s * T.atN| * (piUpper * β) +
      |s| * (piUpper * β * |((T.offset - T.atN : ℤ) : ℚ)| / 32) +
      (if T.offset = T.atN then 0 else cyc) +
      |s| * (piUpper / 20 * expUpper (piUpper * β / 32) + piUpper * β))

theorem termCost_le (T : DilogTerm n) {a : ℚ × ℚ} {β : ℚ} {A : ℂ} (hv : argValid a = true)
    (ha : Between a A.re) (hβ : |A.im| ≤ β) :
    T.twistSlack A + T.prefactorSlack A ≤ termCostUpper T a β := by
  obtain ⟨cu, cl⟩ := cycle_mem hv ha hβ
  simp only [argValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hL := (logNormSine_mem hv.1.1.1.le hv.1.1.2.le ha hβ hv.2).1
  set Ls := Real.log (2 * ‖Complex.sin (π * A)‖)
  have hcyc : max ((T.sign : ℝ) * cycleUpper A) ((T.sign : ℝ) * cycleLower A) ≤
      ((max (scaleUpper T.sign (cycleBounds a β).1) (scaleUpper T.sign (cycleBounds a β).2) : ℚ) :
        ℝ) := by
    rw [Rat.cast_max]
    exact max_le_max (by simpa using le_scaleUpper (k := (T.sign : ℚ)) cu)
      (by simpa using le_scaleUpper (k := (T.sign : ℚ)) cl)
  have hπβ : π * |A.im| ≤ (piUpper : ℝ) * β :=
    mul_le_mul between_pi.2 hβ (abs_nonneg _) (Real.pi_pos.le.trans between_pi.2)
  have he : π / 20 * Real.exp (π * |A.im| / 32) + π * |A.im| ≤
      (piUpper : ℝ) / 20 * (expUpper (piUpper * β / 32) : ℝ) + (piUpper : ℝ) * β := by
    refine add_le_add (mul_le_mul (div_le_div_of_nonneg_right between_pi.2 (by norm_num))
      ((Real.exp_le_exp.2 ?_).trans (exp_le_expUpper _)) (Real.exp_pos _).le
      (div_nonneg (Real.pi_pos.le.trans between_pi.2) (by norm_num))) hπβ
    push_cast
    linarith
  simp only [DilogTerm.twistSlack, DilogTerm.prefactorSlack, termCostUpper]
  push_cast
  refine add_le_add (add_le_add ?_ ?_) (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
  · refine max_le_max ?_ ?_
    · split_ifs
      · have h := le_scaleUpper (k := (T.sign : ℚ) *
          max (((∑ i, max (T.coeff i) 0 : ℤ) : ℚ) - 1) 0) hL
        push_cast at h ⊢
        linarith
      · have h := le_scaleUpper (k := (T.sign : ℚ) * ((∑ i, max (T.coeff i) 0 : ℤ) : ℚ)) hL
        push_cast at h ⊢
        linarith
    · have h := le_scaleUpper (k := -((T.sign : ℚ) * ((∑ i, max (-T.coeff i) 0 : ℤ) : ℚ))) hL
      push_cast at h ⊢
      linarith
  · split_ifs
    · simpa using hcyc
    · push_cast
      exact mul_le_mul_of_nonneg_left (sub_le_sub cu.2 cl.1) (abs_nonneg _)
  · have h := le_scaleUpper (k := (T.sign : ℚ) *
      (T.atN + if T.offset < T.atN then (-1 : ℚ) else 0)) hL
    have h' : -((T.sign : ℝ) * π * A.im * T.atN) ≤
        |(T.sign : ℝ) * T.atN| * ((piUpper : ℝ) * β) := by
      refine (neg_le_abs _).trans ?_
      rw [show (T.sign : ℝ) * π * A.im * T.atN = (T.sign : ℝ) * T.atN * (π * A.im) by ring,
        abs_mul, abs_mul π, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left hπβ (abs_nonneg _)
    split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hπβ (abs_nonneg _)) (by norm_num)) (abs_nonneg _)
  · split_ifs
    · simp
    · simpa using hcyc
  · exact mul_le_mul_of_nonneg_left he (abs_nonneg _)

variable (D : DilogData n)

/-- The coefficient of the slope of a summand in `v l`, over `-π`. -/
def slopeCoeff (i l : Fin n) : ℚ :=
  2 * (D.quad i l + D.quad l i) +
    ∑ j, ((D.term j).sign : ℚ) * (D.term j).coeff l * (D.term j).coeff i

/-- The bound of the largest absolute value of a coordinate of the saddle's height. -/
def coordAbs (im : IntBox) (i : ℕ) : ℚ :=
  max (-((im.range i).1 : ℚ) / 2 ^ 20) (((im.range i).2 : ℚ) / 2 ^ 20)

/-- The interval of a coordinate of the saddle's height. -/
def coordInterval (im : IntBox) (i : ℕ) : ℚ × ℚ :=
  (((im.range i).1 : ℚ) / 2 ^ 20, ((im.range i).2 : ℚ) / 2 ^ 20)

theorem coordInterval_mem {im : IntBox} {v : Fin n → ℝ} (h : im.Mem (2 ^ 20) v) (i : Fin n) :
    Between (coordInterval im i) (v i) ∧ |v i| ≤ coordAbs im i := by
  obtain ⟨h1, h2⟩ := h i
  rw [← div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)] at h1
  rw [← le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 20)] at h2
  simp only [coordInterval, coordAbs, Between, Rat.cast_max]
  push_cast
  exact ⟨⟨h1, h2⟩, abs_le'.2 ⟨le_max_of_le_right h2,
    le_max_of_le_left (by rw [neg_div]; linarith)⟩⟩

/-- The bound of `twistCost` at the level one. -/
def twistCostUpper (re im : IntBox) : ℚ :=
  ∑ j, (slackOneUpper (D.term j) +
      termCostUpper (D.term j) (argInterval (D.term j) re) (dirAbs (D.term j) im)) +
    ∑ i, max 0 (piUpper * ∑ l, scaleUpper (-slopeCoeff D i l) (coordInterval im l)) +
    (2 * piUpper * max 0 (∑ i, scaleUpper (-D.linN i) (coordInterval im i)) +
      2 * piUpper * (∑ i, (∑ l, |D.quad i l + D.quad l i| + |D.lin i|) * coordAbs im i) / 32)

/-- The conditions of the bound. -/
def twistCostValid (re : IntBox) : Bool :=
  ((List.finRange n).all fun i => decide (0 ≤ (re.range i).1) &&
    decide ((re.range i).2 ≤ 2 ^ 17)) &&
  (List.finRange D.numTerms).all fun j => argValid (argInterval (D.term j) re)

/-- **The cost of a summand of the twist at level one is below the rational bound.** -/
theorem twistCost_one_le {re im : IntBox} (hv : twistCostValid D re = true) {x₀ v : Fin n → ℝ}
    (hx : re.Mem (2 ^ 17) x₀) (hy : im.Mem (2 ^ 20) v) :
    D.twistCost x₀ v 1 ≤ twistCostUpper D re im := by
  simp only [twistCostValid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hcube, hargs⟩ := hv
  have hπ : π ≤ (piUpper : ℝ) := between_pi.2
  have hpU : (0 : ℝ) ≤ piUpper := Real.pi_pos.le.trans hπ
  have hbox : ∀ l, |x₀ l| ≤ 1 := fun l => by
    obtain ⟨g0, g1⟩ := hcube l (List.mem_finRange l)
    obtain ⟨h1, h2⟩ := hx l
    have g0' : (0 : ℝ) ≤ (re.range l).1 := Int.cast_nonneg g0
    have g1' : ((re.range l).2 : ℝ) ≤ 2 ^ 17 := by exact_mod_cast g1
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  simp only [DilogData.twistCost, twistCostUpper]
  push_cast
  refine add_le_add (add_le_add (sum_le_sum fun j _ => ?_) (sum_le_sum fun i _ => ?_))
    (add_le_add ?_ ?_)
  · rw [add_assoc]
    refine add_le_add (slack_one_le _) (termCost_le _ (hargs j (List.mem_finRange j)) ?_ ?_)
    · rw [DilogTerm.arg_complexPoint]
      simpa using argInterval_mem (D.term j) hx
    · rw [DilogTerm.arg_complexPoint]
      simpa using abs_dir_le (D.term j) hy
  · set U : ℝ := ∑ l, ((scaleUpper (-slopeCoeff D i l) (coordInterval im l) : ℚ) : ℝ)
    have he : D.twistSlope v i = π * ∑ l, ((-slopeCoeff D i l : ℚ) : ℝ) * v l := by
      simp only [DilogData.twistSlope, slopeCoeff, DilogTerm.dir]
      push_cast
      simp only [mul_sum, sum_mul, neg_mul, mul_neg, add_mul, mul_add, sum_neg_distrib,
        sum_add_distrib, neg_add_rev]
      rw [Finset.sum_comm (f := fun x l => π * (((D.term x).sign : ℝ) * _ * _))]
      simp only [mul_comm, mul_left_comm, mul_assoc]
      ring
    have hU : ∑ l, ((-slopeCoeff D i l : ℚ) : ℝ) * v l ≤ U :=
      sum_le_sum fun l _ => le_scaleUpper (coordInterval_mem hy l).1
    rw [he]
    refine max_le (le_max_left _ _) ?_
    rcases le_total 0 U with h | h
    · refine le_max_of_le_right ((mul_le_mul_of_nonneg_left hU Real.pi_pos.le).trans ?_)
      exact mul_le_mul_of_nonneg_right hπ h
    · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left hU Real.pi_pos.le).trans
        (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h))
  · have hU : -∑ i, (D.linN i : ℝ) * v i ≤
        max 0 (∑ i, ((scaleUpper (-D.linN i) (coordInterval im i) : ℚ) : ℝ)) := by
      refine le_max_of_le_right ?_
      rw [← sum_neg_distrib]
      refine sum_le_sum fun i _ => ?_
      have h := le_scaleUpper (k := -D.linN i) (coordInterval_mem hy i).1
      push_cast at h
      linarith
    rw [← mul_neg]
    refine (mul_le_mul_of_nonneg_left hU (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by linarith)
    rw [← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← add_mul, abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (add_le_add ?_ le_rfl)) (coordInterval_mem hy i).2
      (abs_nonneg _) (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hbox l)

end VolumeConjecture.ModularityAux

end
