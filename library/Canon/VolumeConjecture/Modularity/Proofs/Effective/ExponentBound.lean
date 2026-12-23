import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogRemainder

/-!
# The exponent against the potential

Above a point of the strip the real part of the exponent of level `N ≥ 32` differs from `N` times
that of the potential by a constant that is explicit in lower bounds of `sin (π x)` for the real
parts `x` of the arguments.  An imaginary displacement by `δ / N` costs at most `π` for each unit
of displacement of an argument, as `|Im log (1 - e)| ≤ π`; this serves the sums of the twist.

## Main results

* `VolumeConjecture.Expansion.abs_re_logTerm_le`, `VolumeConjecture.Expansion.abs_im_logTerm_le`.
* `VolumeConjecture.Expansion.abs_re_qdilog_sub_le`: one symbol.
* `VolumeConjecture.Expansion.DilogData.abs_re_exponent_sub_sub_tilt_le`: the exponent, the phase
  kept exact in `DilogData.tilt`.
* `VolumeConjecture.Expansion.DilogData.abs_re_exponent_sub_le`: the exponent, by moduli.
-/

noncomputable section

open Complex Finset Canon Canon.QuantumDilog
open Canon.FiveTwo (logTerm hasDerivAt_dilog)
open scoped Real

namespace VolumeConjecture.Expansion

/-- The sine of `π x` between two points is at least the smaller of the values at them. -/
theorem le_sin_pi_of_mem {a b x s : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hsa : s ≤ Real.sin (π * a))
    (hsb : s ≤ Real.sin (π * b)) (hx : x ∈ Set.Icc a b) : s ≤ Real.sin (π * x) := by
  obtain ⟨hax, hxb⟩ := hx
  refine (le_min hsa hsb).trans (strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc
    ⟨by positivity, ?_⟩ ⟨?_, ?_⟩ ⟨mul_le_mul_of_nonneg_left hax Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hxb Real.pi_pos.le⟩)
  · exact mul_le_of_le_one_right Real.pi_pos.le (hax.trans (hxb.trans hb))
  · exact mul_nonneg Real.pi_pos.le (ha.trans (hax.trans hxb))
  · exact mul_le_of_le_one_right Real.pi_pos.le hb

/-- The modulus of `1 - exp (2 π i t)`. -/
theorem norm_one_sub_exp_two_pi (t : ℂ) :
    ‖1 - exp (2 * π * I * t)‖ = 2 * ‖sin (π * t)‖ * Real.exp (-(π * t.im)) := by
  have e : 1 - exp (2 * π * I * t) = -2 * I * exp (π * t * I) * sin (π * t) := by
    have h1 : exp (-(π * t * I)) * exp (π * t * I) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [sin, show 2 * π * I * t = π * t * I + π * t * I by ring, exp_add, neg_mul (π * t) I]
    linear_combination (exp (-(π * t * I)) * exp (π * t * I) - exp (π * t * I) * exp (π * t * I)) *
      I_mul_I - h1
  rw [e, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, Complex.norm_two, norm_exp]
  simp [mul_re, mul_im]
  ring

/-- A bound of the real part of `log (1 - exp (2 π i t))`. -/
theorem abs_re_logTerm_le {t : ℂ} {L : ℝ} (h0 : 0 < t.re) (h1 : t.re < 1) (hL : Real.log 2 ≤ L)
    (hs : Real.exp (-L) ≤ 2 * Real.sin (π * t.re)) :
    |(logTerm t).re| ≤ L + 2 * π * |t.im| := by
  have hsin : 0 < Real.sin (π * t.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (mul_lt_of_lt_one_right Real.pi_pos h1)
  have hn : ‖sin (π * t)‖ ^ 2 = Real.sin (π * t.re) ^ 2 + Real.sinh (π * t.im) ^ 2 := by
    conv_lhs => rw [show (π : ℂ) * t = (π * t.re : ℝ) + (π * t.im : ℝ) * I by
      apply Complex.ext <;> simp]
    rw [Complex.sq_norm, sin_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
      ← ofReal_mul, ← ofReal_mul, normSq_add_mul_I, mul_pow, mul_pow, Real.cosh_sq]
    linear_combination (Real.sinh (π * t.im) ^ 2) * Real.sin_sq_add_cos_sq (π * t.re)
  have hlo : Real.sin (π * t.re) ≤ ‖sin (π * t)‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by rw [hn]; exact le_add_of_nonneg_right (sq_nonneg _))
  have hhi : ‖sin (π * t)‖ ≤ Real.exp (π * |t.im|) := by
    refine (le_of_pow_le_pow_left₀ two_ne_zero (Real.cosh_pos (π * t.im)).le ?_).trans ?_
    · rw [hn, Real.cosh_sq]
      nlinarith [Real.sin_sq_le_one (π * t.re)]
    · rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
      have := Real.exp_le_exp.2 (show -(π * |t.im|) ≤ π * |t.im| by
        linarith [mul_nonneg Real.pi_pos.le (abs_nonneg t.im)])
      linarith
  rw [logTerm, log_re, norm_one_sub_exp_two_pi,
    Real.log_mul (mul_pos two_pos (hsin.trans_le hlo)).ne' (Real.exp_pos _).ne', Real.log_exp, abs_le]
  have hy := abs_le.1 (le_refl |π * t.im|)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hy
  have hpos : 0 < 2 * ‖sin (π * t)‖ := mul_pos two_pos (hsin.trans_le hlo)
  constructor
  · have : -L ≤ Real.log (2 * ‖sin (π * t)‖) := by
      rw [Real.le_log_iff_exp_le hpos]
      linarith
    nlinarith [Real.pi_pos, abs_nonneg t.im]
  · have : Real.log (2 * ‖sin (π * t)‖) ≤ Real.log 2 + π * |t.im| := by
      rw [Real.log_le_iff_le_exp hpos, Real.exp_add, Real.exp_log two_pos]
      linarith
    linarith

/-- The imaginary part of `log (1 - exp (2 π i t))` is at most `π` in absolute value. -/
theorem abs_im_logTerm_le (t : ℂ) : |(logTerm t).im| ≤ π := by
  rw [logTerm, log_im]
  exact abs_arg_le_pi _

/-- The real part of the dilogarithm on a vertical line is `π`-Lipschitz. -/
theorem abs_re_dilog_sub_le_vert {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (y y' : ℝ) :
    |(dilog (x + y' * I)).re - (dilog (x + y * I)).re| ≤ π * |y' - y| := by
  have hd : ∀ s ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun r : ℝ => (dilog (x + r * I)).re)
      (-(logTerm (x + s * I)) * I).re Set.univ s := fun s _ => by
    have hl : HasDerivAt (fun z : ℂ => (x : ℂ) + z * I) I (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (x : ℂ)
    exact (((hasDerivAt_dilog (by simpa using h0) (by simpa using h1)).comp (s : ℂ)
      hl).real_of_complex).hasDerivWithinAt
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := π) hd
    (fun s _ => ?_) (Set.mem_univ y) (Set.mem_univ y')
  · simpa [Real.norm_eq_abs] using h
  · simpa [Real.norm_eq_abs] using abs_im_logTerm_le ((x : ℂ) + s * I)

/-- The real part of the dilogarithm on a horizontal segment. -/
theorem abs_re_dilog_sub_le_horiz {a b y L : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hL : Real.log 2 ≤ L)
    (hsa : Real.exp (-L) ≤ 2 * Real.sin (π * a)) (hsb : Real.exp (-L) ≤ 2 * Real.sin (π * b)) :
    |(dilog (b + y * I)).re - (dilog (a + y * I)).re| ≤ (L + 2 * π * |y|) * |b - a| := by
  set p := min a b
  set r := max a b
  have hp : 0 < p := lt_min ha.1 hb.1
  have hr : r < 1 := max_lt ha.2 hb.2
  have hsin : ∀ s ∈ Set.Icc p r, Real.exp (-L) ≤ 2 * Real.sin (π * s) := fun s hs => by
    have key : Real.exp (-L) / 2 ≤ Real.sin (π * s) := by
      refine le_sin_pi_of_mem hp.le hr.le ?_ ?_ hs
      · rcases min_choice a b with h | h <;> simp only [p, h] <;> linarith
      · rcases max_choice a b with h | h <;> simp only [r, h] <;> linarith
    linarith
  have hd : ∀ s ∈ Set.Icc p r, HasDerivWithinAt (fun u : ℝ => (dilog (u + y * I)).re)
      (-(logTerm (s + y * I))).re (Set.Icc p r) s := fun s hs => by
    have hl : HasDerivAt (fun z : ℂ => z + y * I) 1 (s : ℂ) := (hasDerivAt_id (s : ℂ)).add_const _
    have := (((hasDerivAt_dilog (by simpa using hp.trans_le hs.1)
      (by simpa using hs.2.trans_lt hr)).comp (s : ℂ) hl).real_of_complex).hasDerivWithinAt
      (s := Set.Icc p r)
    simpa using this
  have h := (convex_Icc p r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := L + 2 * π * |y|) hd (fun s hs => ?_)
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  · simpa [Real.norm_eq_abs] using h
  · simpa [Real.norm_eq_abs] using abs_re_logTerm_le (t := (s : ℂ) + y * I)
      (by simpa using hp.trans_le hs.1) (by simpa using hs.2.trans_lt hr) hL (by simpa using hsin s hs)

/-- One symbol: the quantum dilogarithm at a displaced point against `N` times the dilogarithm. -/
theorem abs_re_qdilog_sub_le {N : ℕ} (hN : 32 ≤ N) {a b y y' Y L : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hY : |y'| ≤ Y)
    (hL : Real.log 2 ≤ L)
    (hsa : Real.exp (-L) ≤ 2 * Real.sin (π * a)) (hsb : Real.exp (-L) ≤ 2 * Real.sin (π * b)) :
    |(qdilog N (b + y' * I)).re - N * (dilog (a + y * I)).re| ≤
      π * Real.exp (π * Y + L) / (10 * N) + N * |b - a| * (L + 2 * π * Y) + N * π * |y' - y| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 := norm_qdilog_sub_mul_dilog_le hN (t := (b : ℂ) + y' * I) (by simpa using hb.1)
    (by simpa using hb.2)
  have hre : |(qdilog N (b + y' * I)).re - N * (dilog (b + y' * I)).re| ≤
      π * Real.exp (π * Y + L) / (10 * N) := by
    refine le_trans ?_ (h1.trans ?_)
    · have := abs_re_le_norm (qdilog N ((b : ℂ) + y' * I) - N * dilog (b + y' * I))
      simpa using this
    · have hs : 0 < Real.sin (π * b) := by linarith [Real.exp_pos (-L)]
      have he : ((b : ℂ) + y' * I).im = y' ∧ ((b : ℂ) + y' * I).re = b := by simp
      rw [he.1, he.2, Real.exp_add, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : Real.exp (-(π * y')) ≤ Real.exp (π * Y) :=
        Real.exp_le_exp.2 (by nlinarith [abs_le.1 hY, Real.pi_pos])
      have h3 : 1 ≤ 2 * Real.sin (π * b) * Real.exp L := by
        have := mul_le_mul_of_nonneg_right hsb (Real.exp_pos L).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      calc π * Real.exp (-(π * y')) * (10 * N)
          ≤ π * Real.exp (π * Y) * (10 * N) := by gcongr
        _ ≤ π * Real.exp (π * Y) * (10 * N) * (2 * Real.sin (π * b) * Real.exp L) :=
            le_mul_of_one_le_right (by positivity) h3
        _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left
    ((abs_re_dilog_sub_le_horiz (y := y') ha hb hL hsa hsb).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left hY
        Real.two_pi_pos.le) L) (abs_nonneg _))) hN'.le
  have h3 := mul_le_mul_of_nonneg_left (abs_re_dilog_sub_le_vert ha.1 ha.2 y y') hN'.le
  rw [← abs_of_pos hN', ← abs_mul, mul_sub, abs_of_pos hN'] at h2 h3
  obtain ⟨p1, p1'⟩ := abs_le.1 hre
  obtain ⟨p2, p2'⟩ := abs_le.1 h2
  obtain ⟨p3, p3'⟩ := abs_le.1 h3
  rw [abs_le]
  constructor <;> linarith

namespace DilogData

variable {n : ℕ} (D : DilogData n)

/-- The slope of the phase of order `N⁰` in the imaginary direction, divided by `-2π`. -/
def phaseSlope (i : Fin n) : ℝ := (D.lin i : ℝ) - (∑ l, ((D.quad i l : ℝ) + D.quad l i)) / 2

/-- The slope of the phase of order `N` at most, for a point of the cube, divided by `2π`. -/
def phaseWeight (i : Fin n) : ℝ := (∑ l, |(D.quad i l : ℝ) + D.quad l i|) + |(D.linN i : ℝ)|

/-- The imaginary part of the quadratic phase. -/
theorem im_sum_quad (x y : Fin n → ℝ) :
    (∑ i, ∑ j, (D.quad i j : ℂ) * complexPoint x y i * complexPoint x y j).im =
      ∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) * y i := by
  have h : (∑ i, ∑ j, (D.quad i j : ℂ) * complexPoint x y i * complexPoint x y j).im =
      ∑ i, ∑ j, (D.quad i j : ℝ) * (x i * y j + y i * x j) := by
    simp only [im_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp [complexPoint_apply]
      ring
  rw [h]
  simp only [mul_add, sum_add_distrib, add_mul, sum_mul]
  rw [add_comm, sum_comm (f := fun i j => (D.quad i j : ℝ) * (x i * y j))]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)
    (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring)

/-- The imaginary part of the phase of order `N⁰`. -/
theorem im_sum_slope (x y : Fin n → ℝ) :
    (-(∑ i, ∑ j, (D.quad i j : ℂ) * (complexPoint x y i + complexPoint x y j)) / 2 +
      ∑ i, ((D.lin i : ℂ) * complexPoint x y i - (D.linN i : ℂ) / 2)).im =
      ∑ i, D.phaseSlope i * y i := by
  have h : (∑ i, ∑ j, (D.quad i j : ℂ) * (complexPoint x y i + complexPoint x y j)).im =
      ∑ i, (∑ l, ((D.quad i l : ℝ) + D.quad l i)) * y i := by
    have h' : (∑ i, ∑ j, (D.quad i j : ℂ) * (complexPoint x y i + complexPoint x y j)).im =
        ∑ i, ∑ j, (D.quad i j : ℝ) * (y i + y j) := by
      simp only [im_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [complexPoint_apply]
    rw [h']
    simp only [mul_add, sum_add_distrib, add_mul, sum_mul]
    congr 1
    rw [sum_comm]
  simp only [add_im, neg_im, Complex.div_ofNat_im, h, im_sum]
  rw [neg_div, sum_div, neg_add_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [phaseSlope, complexPoint_apply]
  ring

/-- The real part of the phase of the potential. -/
theorem re_potential_phase_eq (x y : Fin n → ℝ) :
    (2 * π * I * (∑ i, ∑ j, (D.quad i j : ℂ) * complexPoint x y i * complexPoint x y j +
        ∑ i, (D.linN i : ℂ) * complexPoint x y i)).re =
      -(2 * π) * (∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * y i) := by
  have h : (∑ i, (D.linN i : ℂ) * complexPoint x y i).im = ∑ i, (D.linN i : ℝ) * y i := by
    simp [complexPoint_apply]
  have e : ∀ w : ℂ, (2 * π * I * w).re = -(2 * π) * w.im := fun w => by simp
  rw [e, add_im, D.im_sum_quad, h, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- The real part of the phase of the exponent at a point. -/
theorem re_phase_eq {N : ℕ} (hN : 0 < N) (x y : Fin n → ℝ) :
    (2 * π * I / N * D.phase N fun i => N * complexPoint x y i - 1 / 2).re =
      -(2 * π * N) * (∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * y i) -
        2 * π * ∑ i, D.phaseSlope i * y i := by
  have e : ∀ w : ℂ, (2 * π * I * w).re = -(2 * π) * w.im := fun w => by simp
  have h1 : (D.phaseCoeff 1 0 / (N : ℂ)).re = 0 := by
    simp [phaseCoeff, Complex.div_natCast_re]
  rw [D.two_pi_I_div_mul_phase hN, add_re, add_re, h1, mul_re, natCast_re, natCast_im, zero_mul,
    sub_zero, D.re_potential_phase_eq, phaseCoeff, e, D.im_sum_slope]
  ring

/-- The contribution of the phase to the exponent at height `y` less `N` times the potential at
height `y - δ / N`: the displacement along the slope of order `N`, and the slope of order `N⁰`. -/
def tilt (x y δ : Fin n → ℝ) : ℝ :=
  -(2 * π) * ((∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * δ i) +
    ∑ i, D.phaseSlope i * y i)

/-- The exponent against the potential with the phase kept exact: only the symbols are
estimated. -/
theorem abs_re_exponent_sub_sub_tilt_le {N : ℕ} (hN : 32 ≤ N) {x y δ : Fin n → ℝ}
    {Y L : Fin D.numTerms → ℝ}
    (ha : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ∀ j, (D.term j).realArg x + ((D.term j).shift).re / N ∈ Set.Ioo (0 : ℝ) 1)
    (hY : ∀ j, |(D.term j).dir fun i => y i + δ i / N| ≤ Y j) (hL : ∀ j, Real.log 2 ≤ L j)
    (hsa : ∀ j, Real.exp (-L j) ≤ 2 * Real.sin (π * (D.term j).realArg x))
    (hsb : ∀ j, Real.exp (-L j) ≤
      2 * Real.sin (π * ((D.term j).realArg x + ((D.term j).shift).re / N))) :
    |(D.exponent N (complexPoint x fun i => y i + δ i / N)).re -
        N * (D.potential (complexPoint x y)).re - D.tilt x (fun i => y i + δ i / N) δ| ≤
      ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N) +
          |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set y' : Fin n → ℝ := fun i => y i + δ i / N with hy'
  have hterm : ∀ j, |(qdilog N ((D.term j).arg (complexPoint x y') + (D.term j).shift / N)).re -
        N * (dilog ((D.term j).arg (complexPoint x y))).re| ≤
      π * Real.exp (π * Y j + L j) / (10 * N) +
        |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ| := fun j => by
    have him : ((D.term j).shift).im = 0 := by simp [DilogTerm.shift]
    have e1 : (D.term j).arg (complexPoint x y') + (D.term j).shift / N =
        (((D.term j).realArg x + ((D.term j).shift).re / N : ℝ) : ℂ) +
          ((D.term j).dir y' : ℝ) * I := by
      rw [DilogTerm.arg_complexPoint]
      apply Complex.ext <;> simp [Complex.div_natCast_re, Complex.div_natCast_im, him]
    rw [e1, DilogTerm.arg_complexPoint]
    refine (abs_re_qdilog_sub_le hN (ha j) (hb j) (hY j) (hL j) (hsa j) (hsb j)).trans_eq ?_
    have e2 : (D.term j).dir y' - (D.term j).dir y = (D.term j).dir δ / N := by
      simp only [DilogTerm.dir, hy', ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [add_sub_cancel_left, e2, abs_div, abs_div, abs_of_pos hN']
    field_simp
  have hsum : |∑ j, ((D.term j).sign : ℝ) *
      ((qdilog N ((D.term j).arg (complexPoint x y') + (D.term j).shift / N)).re -
        N * (dilog ((D.term j).arg (complexPoint x y))).re)| ≤
      ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N) +
        |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hterm j) (abs_nonneg _))
  have hlin : (N : ℝ) * ∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * y' i =
      N * ∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * y i +
        ∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * δ i := by
    simp only [hy', mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp
  set P := ∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * y i
  set S := ∑ j, ((D.term j).sign : ℝ) *
    ((qdilog N ((D.term j).arg (complexPoint x y') + (D.term j).shift / N)).re -
      N * (dilog ((D.term j).arg (complexPoint x y))).re)
  have key : (D.exponent N (complexPoint x y')).re - N * (D.potential (complexPoint x y)).re =
      -S - 2 * π * ((∑ i, ((∑ l, ((D.quad i l : ℝ) + D.quad l i) * x l) + D.linN i) * δ i) +
        ∑ i, D.phaseSlope i * y' i) := by
    rw [exponent, potential, add_re, add_re, neg_re, neg_re, re_sum, re_sum, D.re_phase_eq hN0,
      D.re_potential_phase_eq]
    simp only [mul_re, intCast_re, intCast_im, zero_mul, sub_zero, sub_re, natCast_re, natCast_im,
      S, mul_sub, sum_sub_distrib, mul_add, mul_sum]
    simp only [← mul_sum, mul_left_comm ((D.term _).sign : ℝ) (N : ℝ)]
    linear_combination (-(2 * π)) * hlin
  rw [key, tilt, neg_mul, sub_neg_eq_add, sub_add_cancel, abs_neg]
  exact hsum

/-- The tilt over a point of the cube by moduli. -/
theorem abs_tilt_le {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (y δ : Fin n → ℝ) :
    |D.tilt x y δ| ≤
      2 * π * (∑ i, D.phaseWeight i * |δ i| + ∑ i, |D.phaseSlope i| * |y i|) := by
  rw [tilt, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul _ _).le)))) Real.two_pi_pos.le
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)) le_rfl)) (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hx l)

/-- **The exponent against the potential.** At `x + i (y + δ / N)`, with the arguments of `x` and
their displacements in the strip and `exp (-L j)` below twice their sines, the real part of the
exponent differs from `N` times that of the potential at `x + i y` by at most an explicit
constant. -/
theorem abs_re_exponent_sub_le {N : ℕ} (hN : 32 ≤ N) {x y δ : Fin n → ℝ}
    {Y L : Fin D.numTerms → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (ha : ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1)
    (hb : ∀ j, (D.term j).realArg x + ((D.term j).shift).re / N ∈ Set.Ioo (0 : ℝ) 1)
    (hY : ∀ j, |(D.term j).dir fun i => y i + δ i / N| ≤ Y j) (hL : ∀ j, Real.log 2 ≤ L j)
    (hsa : ∀ j, Real.exp (-L j) ≤ 2 * Real.sin (π * (D.term j).realArg x))
    (hsb : ∀ j, Real.exp (-L j) ≤
      2 * Real.sin (π * ((D.term j).realArg x + ((D.term j).shift).re / N))) :
    |(D.exponent N (complexPoint x fun i => y i + δ i / N)).re -
        N * (D.potential (complexPoint x y)).re| ≤
      ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N) +
          |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) +
        2 * π * (∑ i, D.phaseWeight i * |δ i| + ∑ i, |D.phaseSlope i| * |y i + δ i / N|) := by
  rw [← sub_add_cancel
    ((D.exponent N (complexPoint x fun i => y i + δ i / N)).re -
      N * (D.potential (complexPoint x y)).re) (D.tilt x (fun i => y i + δ i / N) δ)]
  exact (abs_add_le _ _).trans (add_le_add
    (D.abs_re_exponent_sub_sub_tilt_le hN ha hb hY hL hsa hsb) (D.abs_tilt_le hx _ δ))

/-- The tilt at the displaced heights exceeds that at the heights by a multiple of `1 / N`. -/
theorem tilt_displaced_le {N₀ N : ℕ} (h0 : 0 < N₀) (hN : N₀ ≤ N) (x y δ : Fin n → ℝ) :
    D.tilt x (fun i => y i + δ i / N) δ ≤
      D.tilt x y δ + 2 * π * (∑ i, |D.phaseSlope i| * |δ i|) / N₀ := by
  have e : D.tilt x (fun i => y i + δ i / N) δ =
      D.tilt x y δ + -(2 * π) * ∑ i, D.phaseSlope i * (δ i / N) := by
    simp only [tilt, mul_add, sum_add_distrib]
    ring
  rw [e, add_le_add_iff_left, neg_mul, ← mul_neg, mul_div_assoc, sum_div, ← sum_neg_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) Real.two_pi_pos.le
  refine (neg_le_abs _).trans ?_
  rw [abs_mul, abs_div, Nat.abs_cast, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (Nat.cast_pos.2 h0)
    (Nat.cast_le.2 hN)) (abs_nonneg _)

end DilogData

end VolumeConjecture.Expansion

end
