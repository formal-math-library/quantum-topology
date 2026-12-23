/-
Tests of sliced presentations of knots.
-/
import Canon.Topology.Knot.Kontsevich.SlicedPresentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Tests for sliced presentations

* The round circle in a vertical plane is presented by a minimum and a maximum.
* The circle twisted by half a turn, whose diagram is a figure eight, is presented by a minimum, a
  braiding `B₋` and a maximum; its crossing is no `B₊`.
* Every presentation starts with a minimum, ends with a maximum and has at least two slices.
* Two straight strings crossing form `B₊` when the one rising to the right is in front, and not
  `B₋`; two vertical strings form no braiding.
* The strings at `0, ε, 1` below and `0, 1 - ε, 1` above form `A₊` and not `A₋`.
* Bunches of two strings braid and reassociate; a bystander that moves or a wrong top position
  spoils either.
* A crossing of width `ε` beside a string at distance `1` has the scales of an event, a crossing of
  width `1` beside a string at distance `ε` has not.
-/

namespace ParametrizedKnot.SlicedPresentationSanity

open Set Filter Asymptotics Real SlicedPresentation
open scoped Topology ContDiff

/-- The unit circle of the plane of the coordinates `x₀` and `x₂`. -/
noncomputable def uprightCircle : ParametrizedKnot where
  toFun z := !₂[(z : ℂ).re, 0, (z : ℂ).im]
  injective' z w h := by
    have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h2
    exact Circle.ext (Complex.ext h0 h2)
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => ![cos t, 0, sin t]) ![-sin t, 0, cos t] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [hasDerivAt_cos t, hasDerivAt_const t (0 : ℝ), hasDerivAt_sin t]
    have hd' : HasDerivAt (fun t => !₂[cos t, 0, sin t]) !₂[-sin t, 0, cos t] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h; have h0 := congrArg (· 0) h; have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, neg_eq_zero] at h0 h2
    have := sin_sq_add_cos_sq t
    rw [h0, h2] at this
    norm_num at this

theorem uprightCircle_apply_zero (z : Circle) : uprightCircle z 0 = (z : ℂ).re := rfl

theorem uprightCircle_apply_two (z : Circle) : uprightCircle z 2 = (z : ℂ).im := rfl

theorem height_uprightCircle : uprightCircle.height = sin := by
  funext θ
  rw [height, uprightCircle_apply_two, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem uprightCircle_exp (θ : ℝ) :
    uprightCircle (Circle.exp θ) 0 = cos θ ∧ uprightCircle (Circle.exp θ) 2 = sin θ := by
  rw [uprightCircle_apply_zero, uprightCircle_apply_two, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

theorem isString_right {A : Set ℝ} (hA : A ⊆ Ioo (-1) 1) :
    IsString uprightCircle A fun t => Circle.exp (arcsin t) := by
  refine ⟨(Circle.exp.continuous.comp continuous_arcsin).continuousOn, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hA ht
  refine ⟨by rw [(uprightCircle_exp _).2, sin_arcsin h1.le h2.le], fun θ hθ => ?_⟩
  rw [height_uprightCircle, Real.deriv_sin]
  have h := congrArg (fun z => uprightCircle z 0) hθ
  simp only [(uprightCircle_exp _).1, cos_arcsin] at h
  rw [h]
  exact (sqrt_pos.2 (by nlinarith)).ne'

theorem isString_left {A : Set ℝ} (hA : A ⊆ Ioo (-1) 1) :
    IsString uprightCircle A fun t => Circle.exp (π - arcsin t) := by
  refine ⟨(Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn,
    fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hA ht
  refine ⟨by rw [(uprightCircle_exp _).2, sin_pi_sub, sin_arcsin h1.le h2.le], fun θ hθ => ?_⟩
  rw [height_uprightCircle, Real.deriv_sin]
  have h := congrArg (fun z => uprightCircle z 0) hθ
  simp only [(uprightCircle_exp _).1, cos_pi_sub, cos_arcsin] at h
  rw [h]
  exact (neg_neg_of_pos (sqrt_pos.2 (by nlinarith))).ne

theorem exp_arcsin_or (z : Circle) :
    Circle.exp (π - arcsin (z : ℂ).im) = z ∨ Circle.exp (arcsin (z : ℂ).im) = z := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact Circle.normSq_coe z
  have h1 : -1 ≤ (z : ℂ).im := by nlinarith [mul_self_nonneg (z : ℂ).re]
  have h2 : (z : ℂ).im ≤ 1 := by nlinarith [mul_self_nonneg (z : ℂ).re]
  have hs : √(1 - (z : ℂ).im ^ 2) = |(z : ℂ).re| := by
    rw [← sqrt_sq_eq_abs]; congr 1; linarith [hn, sq (z : ℂ).re, sq (z : ℂ).im]
  rcases le_total 0 (z : ℂ).re with h | h
  · right
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_arcsin, hs, abs_of_nonneg h]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_arcsin h1 h2]
  · left
    refine Circle.ext (Complex.ext ?_ ?_)
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_pi_sub, cos_arcsin, hs,
        abs_of_nonpos h, neg_neg]
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_sub, sin_arcsin h1 h2]

theorem uprightCircle_im_mem (z : Circle) : uprightCircle z 2 ∈ Icc (-1) 1 := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply]; exact Circle.normSq_coe z
  rw [uprightCircle_apply_two]
  constructor <;> nlinarith [mul_self_nonneg (z : ℂ).re]

/-- The lower half of the upright circle is a minimum whose legs end at `-1` and `1`. -/
theorem uprightCircle_isSlice_min :
    IsMinimum 0 uprightCircle (-2) 0 0 2 (fun _ => 0)
      (fun j => if j = 0 then -1 else 1) := by
  have hu : uIcc (-1 : ℝ) 0 = Icc (-1) 0 := uIcc_of_le (by norm_num)
  have hA : uIcc (-1 : ℝ) 0 \ {-1} ⊆ Ioo (-1) 1 := fun t ht => by
    rw [hu] at ht
    exact ⟨ht.1.1.lt_of_ne (Ne.symm ht.2), by linarith [ht.1.2]⟩
  refine ⟨le_rfl, rfl, ⟨-1, ⟨by norm_num, by norm_num⟩, -(π / 2),
    fun _ t => Circle.exp (arcsin t), fun t => Circle.exp (π - arcsin t),
    fun t => Circle.exp (arcsin t),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, isString_left hA, isString_right hA, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [height_uprightCircle, Real.deriv_sin, cos_neg, cos_pi_div_two]
  · rw [height_uprightCircle, Real.deriv_sin, Real.deriv_cos, sin_neg, sin_pi_div_two]; norm_num
  · beta_reduce
    rw [arcsin_neg_one]
    exact (congrArg Circle.exp (by ring)).trans (Circle.periodic_exp (-(π / 2)))
  · beta_reduce
    rw [arcsin_neg_one]
  · exact (Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn
  · exact (Circle.exp.continuous.comp continuous_arcsin).continuousOn
  · beta_reduce
    rw [(uprightCircle_exp _).2]; simp [sin_add]
  · beta_reduce
    rw [(uprightCircle_exp _).1]; simp
  · beta_reduce
    rw [(uprightCircle_exp _).1]; simp
  · intro t ht
    obtain ⟨h1, h2⟩ := hA ht
    simp only [(uprightCircle_exp _).1, cos_pi_sub, cos_arcsin]
    have := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by nlinarith)
    have h3 := sqrt_le_one.2 (show 1 - t ^ 2 ≤ 1 by nlinarith)
    simp only [if_true, one_ne_zero, if_false, zero_add]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro z hz
    exact Or.inr ⟨(z : ℂ).im, by rw [hu]; exact ⟨(uprightCircle_im_mem z).1, hz.2⟩,
      exp_arcsin_or z⟩

theorem uprightCircle_isSlice_max :
    IsMaximum 0 uprightCircle 0 2 2 0 (fun j => if j = 0 then -1 else 1)
      (fun _ => 0) := by
  have hu : uIcc (1 : ℝ) 0 = Icc 0 1 := uIcc_of_ge zero_le_one
  have hA : uIcc (1 : ℝ) 0 \ {1} ⊆ Ioo (-1) 1 := fun t ht => by
    rw [hu] at ht
    exact ⟨by linarith [ht.1.1], ht.1.2.lt_of_ne ht.2⟩
  refine ⟨le_rfl, rfl, ⟨1, ⟨by norm_num, by norm_num⟩, π / 2,
    fun _ t => Circle.exp (arcsin t), fun t => Circle.exp (π - arcsin t),
    fun t => Circle.exp (arcsin t),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, isString_left hA, isString_right hA, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [height_uprightCircle, Real.deriv_sin, cos_pi_div_two]
  · rw [height_uprightCircle, Real.deriv_sin, Real.deriv_cos, sin_pi_div_two]; norm_num
  · beta_reduce
    rw [arcsin_one]; ring_nf
  · beta_reduce
    rw [arcsin_one]
  · exact (Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn
  · exact (Circle.exp.continuous.comp continuous_arcsin).continuousOn
  · beta_reduce
    rw [(uprightCircle_exp _).2]; simp
  · beta_reduce
    rw [(uprightCircle_exp _).1]; simp
  · beta_reduce
    rw [(uprightCircle_exp _).1]; simp
  · intro t ht
    obtain ⟨h1, h2⟩ := hA ht
    simp only [(uprightCircle_exp _).1, cos_pi_sub, cos_arcsin]
    have := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by nlinarith)
    have h3 := sqrt_le_one.2 (show 1 - t ^ 2 ≤ 1 by nlinarith)
    simp only [if_true, one_ne_zero, if_false, zero_add]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro z hz
    exact Or.inr ⟨(z : ℂ).im, by rw [hu]; exact ⟨hz.1, (uprightCircle_im_mem z).2⟩,
      exp_arcsin_or z⟩

/-- The upright circle is presented by a minimum below a maximum, with two strings at the fixed
positions `-1` and `1` on the middle line. -/
theorem exists_slicedPresentation_uprightCircle :
    ∃ S : SlicedPresentation uprightCircle 1, S.numSlices = 2 ∧ S.numStrings 1 = 2 ∧
      ∀ ε, S.pos 1 ε 0 = -1 ∧ S.pos 1 ε 1 = 1 := by
  have hmid : ∀ x, (∃ z, uprightCircle z 2 = 0 ∧ uprightCircle z 0 = x) ↔
      ∃ j < 2, (if j = 0 then (-1 : ℝ) else 1) = x := by
    refine fun x => ⟨?_, ?_⟩
    · rintro ⟨z, h2, h0⟩
      have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
        rw [← Complex.normSq_apply]; exact Circle.normSq_coe z
      rw [uprightCircle_apply_two] at h2
      rw [uprightCircle_apply_zero] at h0
      rw [h2, h0] at hn
      rcases mul_self_eq_one_iff.1 (by linarith : x * x = 1) with h | h
      · exact ⟨1, one_lt_two, by simp [h]⟩
      · exact ⟨0, two_pos, by simp [h]⟩
    · rintro ⟨j, -, rfl⟩
      by_cases hj : j = 0
      · exact ⟨Circle.exp π, by rw [(uprightCircle_exp _).1, (uprightCircle_exp _).2]; simp [hj]⟩
      · exact ⟨Circle.exp 0, by rw [(uprightCircle_exp _).1, (uprightCircle_exp _).2]; simp [hj]⟩
  refine ⟨{
    ε₀_pos := one_pos
    knot := fun _ => uprightCircle
    continuousOn_knot := ?_
    isotopic := ?_
    numSlices := 2
    cut := fun i _ => 2 * (i : ℝ) - 2
    continuousOn_cut := fun i _ => continuousOn_const
    cut_lt := fun ε _ i _ => by push_cast; linarith
    mem_Ioo := fun ε _ z => ?_
    numStrings := fun i => if i = 1 then 2 else 0
    pos := fun i _ j => if i = 1 then (if j = 0 then -1 else 1) else 0
    pos_lt := fun ε _ i _ j k hjk hk => ?_
    mem_pos := fun ε _ i hi x => ?_
    eq_of_pos := fun ε _ i _ z z' h h' hx => ?_
    gap_asymptotic := fun i _ j hj => ?_
    hasEvent := fun i hi => ?_ }, rfl, rfl, fun _ => ⟨by simp, by simp⟩⟩
  · have hc : Continuous fun z : Circle => uprightCircle z :=
      show Continuous fun z : Circle => (!₂[(z : ℂ).re, 0, (z : ℂ).im] : EuclideanSpace ℝ (Fin 3)) by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
    exact (hc.comp continuous_snd).continuousOn
  · exact fun ε _ => ⟨{
      interval := univ
      knot := fun _ => uprightCircle
      isSmoothFamily := ⟨ordConnected_univ, (uprightCircle.contDiff'.comp contDiff_snd).contDiffOn⟩
      base := 0
      base_mem := mem_univ _
      knot_base := rfl }, 0, mem_univ _, rfl⟩
  · have h := uprightCircle_im_mem z
    constructor <;> push_cast <;> linarith [h.1, h.2]
  · by_cases hi : i = 1
    · simp only [hi, if_true] at hk ⊢
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by omega
      norm_num
    · simp [hi] at hk
  · have key : ∀ z, uprightCircle z 2 = 2 * (i : ℝ) - 2 → i = 1 := fun z hz => by
      have h := uprightCircle_im_mem z
      rw [hz] at h
      interval_cases i <;> norm_num at h
      rfl
    by_cases h1 : i = 1
    · subst h1
      simpa using hmid x
    · simp only [if_neg h1, Nat.not_lt_zero, false_and, exists_false, iff_false]
      rintro ⟨z, hz, -⟩
      exact h1 (key z hz)
  · exact Circle.ext (Complex.ext hx (h.trans h'.symm))
  · by_cases hi : i = 1
    · simp only [hi, if_true] at hj ⊢
      obtain rfl : j = 0 := by omega
      exact ⟨0, 2, two_pos, by norm_num⟩
    · simp [hi] at hj
  · interval_cases i
    · refine Or.inl ⟨0, fun ε _ => by simpa using uprightCircle_isSlice_min, ?_⟩
      intro j hj hj'
      simp at hj hj'
      omega
    · refine Or.inr (Or.inl ⟨0, fun ε _ => ?_, ?_⟩)
      · norm_num
        exact uprightCircle_isSlice_max
      · intro j hj hj'
        simp at hj hj'
        omega

/-- The circle twisted by half a turn: its diagram is a figure eight with the crossing at the
origin, the string rising to the right being behind. -/
noncomputable def twistedCircle : ParametrizedKnot where
  toFun z := !₂[(z : ℂ).re * (z : ℂ).im, (z : ℂ).re, (z : ℂ).im]
  injective' z w h := by
    have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h1 h2
    exact Circle.ext (Complex.ext h1 h2)
  contDiff' := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact contDiff_euclidean.2 fun i => by
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  deriv_ne_zero' t := by
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hd : HasDerivAt (fun t => ![cos t * sin t, cos t, sin t])
        ![-sin t * sin t + cos t * cos t, -sin t, cos t] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [(hasDerivAt_cos t).mul (hasDerivAt_sin t), hasDerivAt_cos t, hasDerivAt_sin t]
    have hd' : HasDerivAt (fun t => !₂[cos t * sin t, cos t, sin t])
        !₂[-sin t * sin t + cos t * cos t, -sin t, cos t] t :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
    rw [hd'.deriv]
    intro h; have h1 := congrArg (· 1) h; have h2 := congrArg (· 2) h
    simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, neg_eq_zero] at h1 h2
    have := sin_sq_add_cos_sq t
    rw [h1, h2] at this
    norm_num at this

theorem twistedCircle_apply (z : Circle) : twistedCircle z 0 = (z : ℂ).re * (z : ℂ).im ∧
    twistedCircle z 1 = (z : ℂ).re ∧ twistedCircle z 2 = (z : ℂ).im := ⟨rfl, rfl, rfl⟩

theorem height_twistedCircle : twistedCircle.height = sin := by
  funext θ
  rw [height, (twistedCircle_apply _).2.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem twistedCircle_exp_arcsin {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) :
    (twistedCircle (Circle.exp (arcsin t)) 0 = √(1 - t ^ 2) * t ∧
      twistedCircle (Circle.exp (arcsin t)) 1 = √(1 - t ^ 2) ∧
      twistedCircle (Circle.exp (arcsin t)) 2 = t) ∧
    twistedCircle (Circle.exp (π - arcsin t)) 0 = -(√(1 - t ^ 2) * t) ∧
      twistedCircle (Circle.exp (π - arcsin t)) 1 = -√(1 - t ^ 2) ∧
      twistedCircle (Circle.exp (π - arcsin t)) 2 = t := by
  simp only [(twistedCircle_apply _).1, (twistedCircle_apply _).2.1, (twistedCircle_apply _).2.2,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi_sub,
    sin_pi_sub, cos_arcsin, sin_arcsin h.1 h.2, neg_mul, and_self]

theorem twisted_isString {A : Set ℝ} (hA : A ⊆ Ioo (-1) 1) :
    IsString twistedCircle A (fun t => Circle.exp (arcsin t)) ∧
      IsString twistedCircle A fun t => Circle.exp (π - arcsin t) := by
  refine ⟨⟨(Circle.exp.continuous.comp continuous_arcsin).continuousOn, fun t ht => ?_⟩,
    (Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn,
    fun t ht => ?_⟩
  all_goals
    obtain ⟨h1, h2⟩ := hA ht
    have he := twistedCircle_exp_arcsin (t := t) ⟨h1.le, h2.le⟩
    have hs := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by nlinarith)
    refine ⟨by first | exact he.1.2.2 | exact he.2.2.2, fun θ hθ => ?_⟩
    rw [height_twistedCircle, Real.deriv_sin]
    have h := congrArg (fun z => twistedCircle z 1) hθ
    simp only [he.1.2.1, he.2.2.1, (twistedCircle_apply _).2.1, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re] at h
    rw [h]
  exacts [hs.ne', neg_ne_zero.2 hs.ne']

/-- The height `√2 / 2`, at which the figure eight is widest. -/
theorem level_facts : 0 < √2 / 2 ∧ √2 / 2 < 1 ∧ √(1 - (√2 / 2) ^ 2) = √2 / 2 ∧
    √2 / 2 * (√2 / 2) = 1 / 2 := by
  have h := mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < √2 := by positivity
  refine ⟨by positivity, by nlinarith, ?_, by linarith⟩
  rw [show 1 - (√2 / 2) ^ 2 = (√2 / 2) ^ 2 by nlinarith, sqrt_sq (by positivity)]

theorem sqrt_mul_mem_Icc {t : ℝ} (h : t ∈ Icc (-1 : ℝ) 1) :
    -(1 / 2) ≤ √(1 - t ^ 2) * t ∧ √(1 - t ^ 2) * t ≤ 1 / 2 := by
  have h2 := mul_self_sqrt (show (0 : ℝ) ≤ 1 - t ^ 2 by nlinarith [h.1, h.2])
  constructor <;> nlinarith [sq_nonneg (√(1 - t ^ 2) - t), sq_nonneg (√(1 - t ^ 2) + t)]

theorem twisted_min :
    IsMinimum 0 twistedCircle (-2) (-(√2 / 2)) 0 2 (fun _ => 0)
      (fun j => if j = 0 then -(1 / 2) else 1 / 2) := by
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  have hu : uIcc (-1) (-(√2 / 2)) = Icc (-1) (-(√2 / 2)) := uIcc_of_le (by linarith)
  have hA : uIcc (-1) (-(√2 / 2)) \ {-1} ⊆ Ioo (-1) 1 := fun t ht => by
    rw [hu] at ht
    exact ⟨ht.1.1.lt_of_ne (Ne.symm ht.2), by linarith [ht.1.2]⟩
  have he := twistedCircle_exp_arcsin (t := -(√2 / 2)) ⟨by linarith, by linarith⟩
  refine ⟨le_rfl, rfl, ⟨-1, ⟨by norm_num, by linarith⟩, -(π / 2),
    fun _ t => Circle.exp (arcsin t), fun t => Circle.exp (arcsin t),
    fun t => Circle.exp (π - arcsin t),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (twisted_isString hA).1, (twisted_isString hA).2, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [height_twistedCircle, Real.deriv_sin, cos_neg, cos_pi_div_two]
  · rw [height_twistedCircle, Real.deriv_sin, Real.deriv_cos, sin_neg, sin_pi_div_two]; norm_num
  · beta_reduce
    rw [arcsin_neg_one]
  · beta_reduce
    rw [arcsin_neg_one]
    exact (congrArg Circle.exp (by ring)).trans (Circle.periodic_exp (-(π / 2)))
  · exact (Circle.exp.continuous.comp continuous_arcsin).continuousOn
  · exact (Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn
  · exact (twistedCircle_exp_arcsin ⟨le_rfl, by norm_num⟩).1.2.2
  · simp only [he.1.1, neg_sq, hcs, if_true, mul_neg, hcc]
  · simp only [he.2.1, neg_sq, hcs, Nat.zero_add, one_ne_zero, if_false, mul_neg, hcc, neg_neg]
  · intro t ht
    obtain ⟨h1, h2⟩ := hA ht
    rw [hu] at ht
    obtain ⟨⟨e, -⟩, e', -⟩ := twistedCircle_exp_arcsin (t := t) ⟨h1.le, h2.le⟩
    obtain ⟨hl, hr⟩ := sqrt_mul_mem_Icc (t := t) ⟨h1.le, h2.le⟩
    have hs := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by nlinarith)
    simp only [e, e', if_true, Nat.zero_add, one_ne_zero, if_false]
    refine ⟨hl, ?_, by linarith⟩
    nlinarith [ht.1.2]
  · intro z hz
    exact Or.inr ⟨(z : ℂ).im,
      by rw [hu]; exact ⟨(uprightCircle_im_mem z).1, hz.2⟩, (exp_arcsin_or z).symm⟩

theorem twisted_max :
    IsMaximum 0 twistedCircle (√2 / 2) 2 2 0 (fun j => if j = 0 then -(1 / 2) else 1 / 2)
      (fun _ => 0) := by
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  have hu : uIcc 1 (√2 / 2) = Icc (√2 / 2) 1 := uIcc_of_ge hc1.le
  have hA : uIcc 1 (√2 / 2) \ {1} ⊆ Ioo (-1) 1 := fun t ht => by
    rw [hu] at ht
    exact ⟨by linarith [ht.1.1], ht.1.2.lt_of_ne ht.2⟩
  have he := twistedCircle_exp_arcsin (t := √2 / 2) ⟨by linarith, hc1.le⟩
  refine ⟨le_rfl, rfl, ⟨1, ⟨hc1, by norm_num⟩, π / 2,
    fun _ t => Circle.exp (arcsin t), fun t => Circle.exp (π - arcsin t),
    fun t => Circle.exp (arcsin t),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (twisted_isString hA).2, (twisted_isString hA).1, ?_,
    fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j), ?_⟩,
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rw [height_twistedCircle, Real.deriv_sin, cos_pi_div_two]
  · rw [height_twistedCircle, Real.deriv_sin, Real.deriv_cos, sin_pi_div_two]; norm_num
  · beta_reduce
    rw [arcsin_one]; ring_nf
  · beta_reduce
    rw [arcsin_one]
  · exact (Circle.exp.continuous.comp (continuous_const.sub continuous_arcsin)).continuousOn
  · exact (Circle.exp.continuous.comp continuous_arcsin).continuousOn
  · exact (twistedCircle_exp_arcsin ⟨by norm_num, le_rfl⟩).2.2.2
  · simp only [he.2.1, hcs, if_true, hcc]
  · simp only [he.1.1, hcs, Nat.zero_add, one_ne_zero, if_false, hcc]
  · intro t ht
    obtain ⟨h1, h2⟩ := hA ht
    rw [hu] at ht
    obtain ⟨⟨e, -⟩, e', -⟩ := twistedCircle_exp_arcsin (t := t) ⟨h1.le, h2.le⟩
    obtain ⟨hl, hr⟩ := sqrt_mul_mem_Icc (t := t) ⟨h1.le, h2.le⟩
    have hs := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by nlinarith)
    simp only [e, e', if_true, Nat.zero_add, one_ne_zero, if_false]
    refine ⟨by linarith, ?_, hr⟩
    nlinarith [ht.1.1]
  · intro z hz
    exact Or.inr ⟨(z : ℂ).im,
      by rw [hu]; exact ⟨hz.1, (uprightCircle_im_mem z).2⟩, exp_arcsin_or z⟩

theorem twisted_hasStrings :
    HasStrings twistedCircle (-(√2 / 2)) (√2 / 2) 2
      (fun j => if j = 0 then -(1 / 2) else 1 / 2)
      (fun j t => if j = 0 then Circle.exp (arcsin t) else Circle.exp (π - arcsin t)) := by
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  have hA : Icc (-(√2 / 2)) (√2 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he := twistedCircle_exp_arcsin (t := -(√2 / 2)) ⟨by linarith, by linarith⟩
  refine ⟨fun j hj => ?_, fun z hz => ?_⟩
  · interval_cases j
    · simp only [if_true]
      exact ⟨(twisted_isString hA).1, by rw [he.1.1, neg_sq, hcs, mul_neg, hcc]⟩
    · simp only [one_ne_zero, if_false]
      exact ⟨(twisted_isString hA).2, by rw [he.2.1, neg_sq, hcs, mul_neg, hcc, neg_neg]⟩
  · rcases exp_arcsin_or z with h | h
    · exact ⟨1, one_lt_two, _, hz,
        by simpa only [one_ne_zero, if_false, (twistedCircle_apply _).2.2] using h⟩
    · exact ⟨0, two_pos, _, hz, by simpa only [if_true, (twistedCircle_apply _).2.2] using h⟩

/-- Between the heights `-√2 / 2` and `√2 / 2` the twisted circle is a braiding `B₋`. -/
theorem twistedCircle_isBraidingSlice :
    IsBraidingSlice (-1) 0 1 1 twistedCircle (-(√2 / 2)) (√2 / 2) 2 2
      (fun j => if j = 0 then -(1 / 2) else 1 / 2)
      (fun j => if j = 0 then -(1 / 2) else 1 / 2) := by
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  have hI : ∀ t ∈ Icc (-(√2 / 2)) (√2 / 2), t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨rfl, _, twisted_hasStrings, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    simp only [mem_Ico] at hj
    obtain ⟨⟨e, -⟩, e', -⟩ := twistedCircle_exp_arcsin (hI t ht)
    obtain ⟨⟨a0, -⟩, a1, -⟩ := twistedCircle_exp_arcsin (hI _ ⟨le_rfl, by linarith⟩)
    obtain ⟨hl, hr⟩ := sqrt_mul_mem_Icc (hI t ht)
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals
      simp only [if_true, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, one_ne_zero, if_false, e,
        e', a0, a1, neg_sq, hcs, mul_neg, hcc, neg_neg, min_self, max_self]
      constructor <;> linarith
  · intro j hj; simp only [mem_Ico] at hj
    obtain rfl : j = 0 := by omega
    obtain ⟨⟨e, -⟩, -⟩ := twistedCircle_exp_arcsin (hI _ ⟨by linarith, le_rfl⟩)
    simp only [if_true, e, hcs, hcc]
    norm_num
  · intro j hj; simp only [mem_Ico] at hj
    obtain rfl : j = 1 := by omega
    obtain ⟨-, e, -⟩ := twistedCircle_exp_arcsin (hI _ ⟨by linarith, le_rfl⟩)
    simp only [one_ne_zero, if_false, if_true, e, hcs, hcc]
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro j k hjk t _; simp only [mem_Ico] at hjk
    obtain rfl : j = k := by omega
    ring
  · intro j k hjk hk t _ _
    simp only [mem_Ico]; omega
  · intro j hj k hk
    simp only [mem_Ico] at hj hk
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 1 := by omega
    have hx : ∀ t ∈ Icc (-(√2 / 2)) (√2 / 2),
        twistedCircle (Circle.exp (arcsin t)) 0 - twistedCircle (Circle.exp (π - arcsin t)) 0 =
          2 * (√(1 - t ^ 2) * t) := fun t ht => by
      obtain ⟨⟨e, -⟩, e', -⟩ := twistedCircle_exp_arcsin (hI t ht)
      rw [e, e']; ring
    obtain ⟨⟨e0, e1, -⟩, e0', e1', -⟩ :=
      twistedCircle_exp_arcsin (hI 0 ⟨by linarith, hc0.le⟩)
    simp only [if_true, one_ne_zero, if_false]
    refine ⟨0, ⟨by linarith, hc0⟩, by rw [e0, e0']; simp, fun t ht h => ?_, ⟨2, two_ne_zero, ?_⟩, ?_⟩
    · have hs := sqrt_pos.2 (show (0 : ℝ) < 1 - t ^ 2 by
        nlinarith [ht.1, ht.2])
      have h' := hx t ht
      rw [h, sub_self] at h'
      nlinarith
    · have hd : HasDerivAt (fun t : ℝ => 2 * (√(1 - t ^ 2) * t)) 2 0 := by
        have h1 : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).sqrt (by norm_num)
        simpa using (h1.mul (hasDerivAt_id (0 : ℝ))).const_mul 2
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Icc_mem_nhds (by linarith) hc0) hx)
    · rw [e1, e1']; norm_num

/-- The crossing of the twisted circle is no `B₊`. -/
theorem not_twistedCircle_isBraidingSlice :
    ¬ IsBraidingSlice 1 0 1 1 twistedCircle (-(√2 / 2)) (√2 / 2) 2 2
      (fun j => if j = 0 then -(1 / 2) else 1 / 2)
      (fun j => if j = 0 then -(1 / 2) else 1 / 2) := by
  rintro ⟨-, γ, ⟨hγ, -⟩, -, -, -, -, -, -, -, -, -, h⟩
  obtain ⟨t, ht, -, -, -, hY⟩ := h 0 (by simp) 1 (by simp)
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  -- the depth has no zero in the slice, so it keeps the sign that it has at the bottom
  have key : ∀ j < 2, ∀ v ∈ Icc (-(√2 / 2)) (√2 / 2), twistedCircle (γ j v) 1 ≠ 0 := by
    intro j hj v hv h0
    have h2 := ((hγ j hj).1.2 v hv).1
    rw [(twistedCircle_apply _).2.1] at h0
    rw [(twistedCircle_apply _).2.2] at h2
    have hn := Circle.normSq_coe (γ j v)
    rw [Complex.normSq_apply, h0, h2] at hn
    nlinarith [hv.1, hv.2]
  have hsign : ∀ j < 2, 0 < (if j = 0 then 1 else -1 : ℝ) * twistedCircle (γ j t) 1 := by
    intro j hj
    have hc : ContinuousOn (fun v => twistedCircle (γ j v) 1) (Icc (-(√2 / 2)) (√2 / 2)) := by
      have hcont : Continuous fun z : Circle => twistedCircle z 1 := by
        simp only [(twistedCircle_apply _).2.1]; fun_prop
      exact hcont.comp_continuousOn (hγ j hj).1.1
    have hbot := (hγ j hj).2
    have h2 := ((hγ j hj).1.2 (-(√2 / 2)) ⟨le_rfl, by linarith⟩).1
    rw [(twistedCircle_apply _).1] at hbot
    rw [(twistedCircle_apply _).2.2] at h2
    rw [h2] at hbot
    by_contra hneg
    have hmem : -(√2 / 2) ∈ Icc (-(√2 / 2)) (√2 / 2) := ⟨le_rfl, by linarith⟩
    have htm : t ∈ Icc (-(√2 / 2)) (√2 / 2) := ⟨ht.1.le, ht.2.le⟩
    have hb : 0 < (if j = 0 then 1 else -1 : ℝ) * twistedCircle (γ j (-(√2 / 2))) 1 := by
      rw [(twistedCircle_apply _).2.1]
      interval_cases j <;> norm_num at hbot ⊢ <;> nlinarith
    obtain ⟨v, hv, hv0⟩ := isPreconnected_Icc.intermediate_value htm hmem
      (continuousOn_const.mul hc) ⟨not_lt.1 hneg, hb.le⟩
    rcases mul_eq_zero.1 hv0 with h3 | h3
    · split_ifs at h3 <;> norm_num at h3
    · exact key j hj v hv h3
  have h0 := hsign 0 two_pos
  have h1 := hsign 1 one_lt_two
  simp only [if_true, one_ne_zero, if_false] at h0 h1
  norm_num at hY
  linarith

/-- The twisted circle is presented by a minimum, a braiding and a maximum. -/
theorem exists_slicedPresentation_twistedCircle :
    ∃ S : SlicedPresentation twistedCircle 1,
      S.numSlices = 3 ∧ S.numStrings 1 = 2 ∧ S.numStrings 2 = 2 := by
  obtain ⟨hc0, hc1, hcs, hcc⟩ := level_facts
  refine ⟨{
    ε₀_pos := one_pos
    knot := fun _ => twistedCircle
    continuousOn_knot := ?_
    isotopic := ?_
    numSlices := 3
    cut := fun i _ => if i = 0 then -2 else if i = 1 then -(√2 / 2) else
      if i = 2 then √2 / 2 else 2
    continuousOn_cut := fun i _ => continuousOn_const
    cut_lt := fun ε _ i hi => ?_
    mem_Ioo := fun ε _ z => ?_
    numStrings := fun i => if i = 1 ∨ i = 2 then 2 else 0
    pos := fun i _ j => if i = 1 ∨ i = 2 then (if j = 0 then -(1 / 2) else 1 / 2) else 0
    pos_lt := fun ε _ i _ j k hjk hk => ?_
    mem_pos := fun ε _ i hi x => ?_
    eq_of_pos := fun ε _ i hi z z' h h' hx => ?_
    gap_asymptotic := fun i _ j hj => ?_
    hasEvent := fun i hi => ?_ }, rfl, rfl, rfl⟩
  · have hc : Continuous fun z : Circle => twistedCircle z :=
      show Continuous fun z : Circle =>
          (!₂[(z : ℂ).re * (z : ℂ).im, (z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 3)) by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i <;> simp <;> fun_prop
    exact (hc.comp continuous_snd).continuousOn
  · exact fun ε _ => ⟨{
      interval := univ
      knot := fun _ => twistedCircle
      isSmoothFamily := ⟨ordConnected_univ, (twistedCircle.contDiff'.comp contDiff_snd).contDiffOn⟩
      base := 0
      base_mem := mem_univ _
      knot_base := rfl }, 0, mem_univ _, rfl⟩
  · interval_cases i <;> norm_num <;> linarith
  · have h := uprightCircle_im_mem z
    rw [uprightCircle_apply_two] at h
    rw [(twistedCircle_apply _).2.2]
    norm_num
    constructor <;> linarith [h.1, h.2]
  · by_cases h : i = 1 ∨ i = 2
    · simp only [h, if_true] at hk ⊢
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by omega
      norm_num
    · simp [h] at hk
  · have him : ∀ z : Circle, (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun z => by
      simpa only [uprightCircle_apply_two] using uprightCircle_im_mem z
    by_cases h : i = 1 ∨ i = 2
    · simp only [h, if_true]
      refine ⟨?_, ?_⟩
      · rintro ⟨z, h2, h0⟩
        rw [(twistedCircle_apply _).2.2] at h2
        have hn := Circle.normSq_coe z
        rw [Complex.normSq_apply] at hn
        rw [(twistedCircle_apply _).1] at h0
        have hxx : x * x = 1 / 2 * (1 / 2) := by
          rcases h with rfl | rfl <;> norm_num at h2 <;>
            (rw [h2] at hn h0; subst h0; nlinarith)
        rcases mul_self_eq_mul_self_iff.1 hxx with h3 | h3
        · exact ⟨1, one_lt_two, by simp [h3]⟩
        · exact ⟨0, two_pos, by simp [h3]⟩
      · rintro ⟨j, -, rfl⟩
        rcases h with rfl | rfl
        · obtain ⟨⟨e, -, e2⟩, e', -, e2'⟩ :=
            twistedCircle_exp_arcsin (t := -(√2 / 2)) ⟨by linarith, by linarith⟩
          by_cases hj : j = 0
          · exact ⟨Circle.exp (arcsin (-(√2 / 2))), by rw [e2]; simp, by rw [e, neg_sq, hcs, mul_neg, hcc]; simp [hj]⟩
          · exact ⟨Circle.exp (π - arcsin (-(√2 / 2))), by rw [e2']; simp,
              by rw [e', neg_sq, hcs, mul_neg, hcc, neg_neg]; simp [hj]⟩
        · obtain ⟨⟨e, -, e2⟩, e', -, e2'⟩ :=
            twistedCircle_exp_arcsin (t := √2 / 2) ⟨by linarith, hc1.le⟩
          by_cases hj : j = 0
          · exact ⟨Circle.exp (π - arcsin (√2 / 2)), by rw [e2']; simp, by rw [e', hcs, hcc]; simp [hj]⟩
          · exact ⟨Circle.exp (arcsin (√2 / 2)), by rw [e2]; simp, by rw [e, hcs, hcc]; simp [hj]⟩
    · simp only [if_neg h, Nat.not_lt_zero, false_and, exists_false, iff_false]
      rintro ⟨z, hz, -⟩
      rw [(twistedCircle_apply _).2.2] at hz
      have := him z
      rw [hz] at this
      interval_cases i <;> first | exact h (by omega) | (norm_num at this)
  · simp only [(twistedCircle_apply _).1, (twistedCircle_apply _).2.2] at h h' hx
    refine Circle.ext (Complex.ext ?_ (h.trans h'.symm))
    have h0 : (z : ℂ).im ≠ 0 := by
      rw [h]; interval_cases i <;> norm_num
    rw [h.trans h'.symm] at hx h0
    exact mul_right_cancel₀ h0 hx
  · by_cases h : i = 1 ∨ i = 2
    · simp only [h, if_true] at hj ⊢
      obtain rfl : j = 0 := by omega
      exact ⟨0, 1, one_pos, by norm_num⟩
    · simp [h] at hj
  · interval_cases i
    · refine Or.inl ⟨0, fun ε _ => by simpa using twisted_min, ?_⟩
      intro j hj hj'
      simp at hj hj'
      omega
    · refine Or.inr (Or.inr (Or.inl ⟨-1, 0, 1, 1,
        fun ε _ => by simpa using twistedCircle_isBraidingSlice, ?_, ?_, ?_, ?_, ?_, ?_⟩))
      iterate 2
        intro j hj hj'
        simp at hj hj'
        omega
      iterate 4
        simp only [IsBunch, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, sub_self]
        exact isLittleO_zero _ _
    · refine Or.inr (Or.inl ⟨0, fun ε _ => by simpa using twisted_max, ?_⟩)
      intro j hj hj'
      simp at hj hj'
      omega

/-- A presentation has no string on its outer lines, starts with a minimum, ends with a maximum
and so has at least two slices. -/
theorem first_min_last_max {K : ParametrizedKnot} {ε₀ : ℝ} (S : SlicedPresentation K ε₀) :
    2 ≤ S.numSlices ∧ S.numStrings 0 = 0 ∧ S.numStrings S.numSlices = 0 ∧
      S.numStrings 1 = 2 ∧ S.numStrings (S.numSlices - 1) = 2 := by
  have hε : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by linarith [S.ε₀_pos], by linarith [S.ε₀_pos]⟩
  have h0 : S.numStrings 0 = 0 := by
    by_contra h
    obtain ⟨z, hz, -⟩ := (S.mem_pos _ hε 0 (Nat.zero_le _) _).2 ⟨0, Nat.pos_of_ne_zero h, rfl⟩
    exact absurd hz (S.mem_Ioo _ hε z).1.ne'
  have hn : S.numStrings S.numSlices = 0 := by
    by_contra h
    obtain ⟨z, hz, -⟩ := (S.mem_pos _ hε _ le_rfl _).2 ⟨0, Nat.pos_of_ne_zero h, rfl⟩
    exact absurd hz (S.mem_Ioo _ hε z).2.ne
  have hpos : 0 < S.numSlices := by
    rcases Nat.eq_zero_or_pos S.numSlices with h | h
    · have hz := S.mem_Ioo _ hε (1 : Circle)
      rw [h] at hz
      exact absurd (hz.1.trans hz.2) (lt_irrefl _)
    · exact h
  have h1 : S.numStrings 1 = 2 := by
    have hs := S.hasEvent 0 hpos
    rw [h0] at hs
    rcases hs with ⟨l, h, -⟩ | ⟨l, h, -⟩ | ⟨s, l, p, q, h, -⟩ | ⟨s, l, p, q, r, h, -⟩ <;>
      have h' := h _ hε
    · exact h'.2.1
    · have := h'.2.1; omega
    · obtain ⟨-, γ, -, e1, e2, e3, -⟩ := h'; omega
    · obtain ⟨-, γ, -, e1, e2, e3, e4, -⟩ := h'; omega
  refine ⟨?_, h0, hn, h1, ?_⟩
  · by_contra h
    have h2 : S.numSlices = 1 := by omega
    rw [h2, h1] at hn
    omega
  · have hs := S.hasEvent (S.numSlices - 1) (by omega)
    rw [Nat.sub_add_cancel hpos, hn] at hs
    rcases hs with ⟨l, h, -⟩ | ⟨l, h, -⟩ | ⟨s, l, p, q, h, -⟩ | ⟨s, l, p, q, r, h, -⟩ <;>
      have h' := h _ hε
    · have := h'.2.1; omega
    · exact h'.2.1
    · obtain ⟨e0, γ, -, e1, e2, e3, -⟩ := h'; omega
    · obtain ⟨e0, γ, -, e1, e2, e3, e4, -⟩ := h'; omega

/-- A string rising to the right in front of one rising to the left is `B₊` and not `B₋`. -/
theorem isBraiding_cross :
    IsBraiding 1 0 1 1 2 0 1 (fun j t => if j = 0 then t else 1 - t)
        (fun j _ => if j = 0 then 0 else 1) (fun j => (j : ℝ)) ∧
      ¬ IsBraiding (-1) 0 1 1 2 0 1 (fun j t => if j = 0 then t else 1 - t)
        (fun j _ => if j = 0 then 0 else 1) (fun j => (j : ℝ)) := by
  refine ⟨⟨le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj t ht
    simp only [mem_Ico] at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp [ht.1, ht.2]
  · intro j hj; obtain rfl : j = 0 := by simp only [mem_Ico] at hj; omega
    simp
  · intro j hj; obtain rfl : j = 1 := by simp only [mem_Ico] at hj; omega
    simp
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro j k hjk t _
    simp only [mem_Ico] at hjk
    obtain rfl : j = k := by omega
    ring
  · intro j k hjk hk t _ _
    simp only [mem_Ico]; omega
  · intro j hj k hk
    obtain rfl : j = 0 := by simp only [mem_Ico] at hj; omega
    obtain rfl : k = 1 := by simp only [mem_Ico] at hk; omega
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num, fun t _ h => ?_, ⟨2, two_ne_zero, ?_⟩,
      by norm_num⟩
    · simp only [if_true, one_ne_zero, if_false] at h; linarith
    · simp only [if_true, one_ne_zero, if_false]
      exact ((hasDerivAt_id' (x := (1 / 2 : ℝ))).sub
        ((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_sub 1)).congr_deriv (by norm_num)
  · rintro ⟨-, -, -, -, -, -, -, -, -, h⟩
    obtain ⟨t, -, -, -, -, h'⟩ := h 0 (by simp) 1 (by simp)
    norm_num at h'

/-- Two vertical strings form no braiding. -/
theorem not_isBraiding_vertical (s : ℤˣ) (Y : ℕ → ℝ → ℝ) (R : ℕ → ℝ) :
    ¬ IsBraiding s 0 1 1 2 0 1 (fun j _ => (j : ℝ)) Y R := by
  rintro ⟨-, -, -, -, -, -, -, -, -, h⟩
  obtain ⟨t, -, h', -⟩ := h 0 (by simp) 1 (by simp)
  norm_num at h'

/-- A crossing whose strings leave the strip spanned by their ends is no braiding. -/
theorem not_isBraiding_detour (Y : ℕ → ℝ → ℝ) :
    ¬ IsBraiding 1 0 1 1 2 0 1 (fun j t => if j = 0 then t + 8 * (t * (1 - t)) else 1 - t) Y
      (fun j => (j : ℝ)) := by
  rintro ⟨-, -, -, h, -⟩
  have h' := (h 0 (by simp) (3 / 4) ⟨by norm_num, by norm_num⟩).2
  norm_num at h'

/-- The middle of the strings at `0, ε, 1` moving to `1 - ε` is a reassociation. -/
theorem isReassociation_move {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    IsReassociation 0 1 1 1 3 0 1
      (fun j t => if j = 0 then 0 else if j = 1 then ε + (1 - 2 * ε) * t else 1)
      (fun j => if j = 0 then 0 else if j = 1 then 1 - ε else 1) := by
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    simp only [mem_Ico] at hj
    have h2 : 0 ≤ ε + (1 - 2 * ε) * t := by nlinarith [ht.1]
    have h3 : ε + (1 - 2 * ε) * t ≤ 1 := by nlinarith [ht.2]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [h2, h3]
  · intro j hj; interval_cases j <;> simp
    ring
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro j k hjk hk t ht
    have h2 : 0 < ε + (1 - 2 * ε) * t := by nlinarith [ht.1]
    have h3 : ε + (1 - 2 * ε) * t < 1 := by nlinarith [ht.2]
    interval_cases k <;> interval_cases j <;> simp [h2, h3]
  · intro j k hjk t _
    simp only [mem_Ico] at hjk
    obtain rfl : j = k := by omega
    ring

theorem isLittleO_id_one : (fun ε : ℝ => ε) =o[𝓝[>] 0] fun ε => 1 - ε := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε h
    linarith [hε.2]
  · have h : Tendsto (fun ε : ℝ => ε / (1 - ε)) (𝓝 0) (𝓝 (0 / (1 - 0))) :=
      tendsto_id.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
    rw [zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds

theorem not_isLittleO_one_id : ¬ (fun ε : ℝ => 1 - ε) =o[𝓝[>] 0] fun ε => ε := fun h =>
  absurd (h.trans isLittleO_id_one) (isLittleO_irrefl (Eventually.frequently (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε h'
    linarith [hε.2])))

/-- The strings at `0, ε, 1` below and `0, 1 - ε, 1` above have the scales of `A₊`, not of
`A₋`. -/
theorem isAsymptotic_assoc :
    IsReassociationScale 1 0 1 1 1 3 3
        (fun ε j => if j = 0 then 0 else if j = 1 then ε else 1)
        (fun ε j => if j = 0 then 0 else if j = 1 then 1 - ε else 1) ∧
      ¬ IsReassociationScale (-1) 0 1 1 1 3 3
        (fun ε j => if j = 0 then 0 else if j = 1 then ε else 1)
        (fun ε j => if j = 0 then 0 else if j = 1 then 1 - ε else 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro P _ d _
    simp only [IsBunch, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, sub_self]
    exact ⟨isLittleO_zero _ _, isLittleO_zero _ _, isLittleO_zero _ _⟩
  · unfold gap
    norm_num
    exact isLittleO_id_one
  · rintro ⟨-, -, -, h⟩
    unfold gap at h
    norm_num at h
    exact not_isLittleO_one_id h

/-- A crossing of width `ε` beside a string at distance `1` has the scales of a braiding; a
crossing of width `1 - ε` beside a string at distance `ε` has not. -/
theorem isAsymptotic_braiding :
    IsBraidingScale 0 1 1 3 3
        (fun ε j => if j = 0 then 0 else if j = 1 then ε else 1)
        (fun ε j => if j = 0 then 0 else if j = 1 then ε else 1) ∧
      ¬ IsBraidingScale 0 1 1 3 3
        (fun ε j => if j = 0 then 0 else if j = 1 then 1 - ε else 1)
        (fun ε j => if j = 0 then 0 else if j = 1 then 1 - ε else 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  iterate 2
    intro j hj hj' k hk
    obtain rfl : j = 2 := by simp only [mem_Ico] at hj'; omega
    simp only [mem_Ico] at hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    · simp [isLittleO_id_one]
  iterate 4
    simp only [IsBunch, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, sub_self]
    exact isLittleO_zero _ _
  rintro ⟨h, -⟩
  have h' := h 2 (by norm_num) (by simp) 1 (by simp)
  simp at h'
  exact not_isLittleO_one_id h'

/-- A bunch of two strings rising to the right in front of one string, beside a vertical one. -/
theorem isBraiding_bunch :
    IsBraiding 1 0 2 1 4 0 1
      (fun j t => if j = 0 then 4 * t else if j = 1 then 1 + 4 * t else if j = 2 then 5 - 6 * t
        else 7)
      (fun j _ => if j = 2 then 1 else 0)
      (fun j => if j = 0 then -1 else if j = 1 then 4 else if j = 2 then 5 else 7) := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    simp only [mem_Ico] at hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals norm_num; constructor <;> linarith [ht.1, ht.2]
  · intro j hj; simp only [mem_Ico] at hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals norm_num
  · intro j hj; simp only [mem_Ico] at hj
    obtain rfl : j = 2 := by omega
    norm_num
  · intro j hj hj'; simp only [mem_Ico] at hj'
    obtain rfl : j = 3 := by omega
    norm_num
  · intro j k hjk t _; simp only [mem_Ico] at hjk
    obtain ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ :
        ((j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1)) ∨ (j = 2 ∧ k = 2) := by omega
    all_goals norm_num
  · intro j k hjk hk t ht h
    simp only [mem_Ico]
    interval_cases k <;> interval_cases j <;>
      first
      | omega
      | (norm_num at h <;> linarith [ht.1, ht.2])
  · intro j hj k hk
    simp only [mem_Ico] at hj hk
    obtain rfl : k = 2 := by omega
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · refine ⟨1 / 2, by norm_num, by norm_num, fun t _ h => ?_, ⟨10, by norm_num, ?_⟩, by norm_num⟩
      · norm_num at h; linarith
      · norm_num
        exact (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 4).sub
          (((hasDerivAt_id' (x := (1 / 2 : ℝ))).const_mul 6).const_sub 5)).congr_deriv (by norm_num)
    · refine ⟨2 / 5, by norm_num, by norm_num, fun t _ h => ?_, ⟨10, by norm_num, ?_⟩, by norm_num⟩
      · norm_num at h; linarith
      · norm_num
        exact ((((hasDerivAt_id' (x := (2 / 5 : ℝ))).const_mul 4).const_add 1).sub
          (((hasDerivAt_id' (x := (2 / 5 : ℝ))).const_mul 6).const_sub 5)).congr_deriv (by norm_num)

/-- A crossing beside a string that is not vertical is no braiding. -/
theorem not_isBraiding_moving_bystander :
    ¬ IsBraiding 1 0 1 1 3 0 1 (fun j t => if j = 0 then t else if j = 1 then 1 - t else if j = 2 then 2 + t else (j : ℝ))
      (fun j _ => if j = 0 then 0 else 1) (fun j => if j = 2 then 3 else (j : ℝ)) := by
  rintro ⟨-, -, -, -, -, -, h, -⟩
  have h' := (h 2 (by norm_num) (by simp)).2 1 ⟨zero_le_one, le_rfl⟩
  norm_num at h'

/-- A bunch of two strings and two further strings reassociate. -/
theorem isReassociation_bunch :
    IsReassociation 0 2 1 1 4 0 1
      (fun j t => if j = 0 then 2 - t else if j = 1 then 3 - t else if j = 2 then 5 + 4 * t else 12)
      (fun j => if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 9 else 12) := by
  refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    simp only [mem_Ico] at hj
    have hj4 : j < 4 := by omega
    interval_cases j <;> norm_num <;> constructor <;> linarith [ht.1, ht.2]
  · intro j hj; interval_cases j <;> norm_num
  · intro j hj hj'; simp only [mem_Ico] at hj'; omega
  · intro j k hjk hk t ht
    interval_cases k <;> interval_cases j <;> norm_num <;> linarith [ht.1, ht.2]
  · intro j k hjk t _; simp only [mem_Ico] at hjk
    obtain ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        ((j = 0 ∨ j = 1) ∧ (k = 0 ∨ k = 1)) ∨ (j = 2 ∧ k = 2) ∨ (j = 3 ∧ k = 3) := by omega
    all_goals norm_num

/-- A moving middle string does not end where it began. -/
theorem not_isReassociation_wrong_top :
    ¬ IsReassociation 0 1 1 1 3 0 1
      (fun j t => if j = 0 then 0 else if j = 1 then 1 / 4 + 1 / 2 * t else 1)
      (fun j => if j = 0 then 0 else if j = 1 then 1 / 4 else 1) := by
  rintro ⟨-, -, -, -, -, h, -⟩
  have h' := h 1 (by norm_num)
  norm_num at h'

/-- A minimum of width `ε` at distance `ε ^ 2` from a string has not the scales of an event. -/
theorem not_isAsymptotic_min :
    ¬ IsExtremumScale (fun ε j => if j = 0 then 0 else if j = 1 then ε else if j = 2 then ε + ε ^ 2 else 1)
      3 0 := by
  intro h
  have h' := h 2 (by norm_num) (by simp) 1 (by simp)
  simp at h'
  exact isLittleO_irrefl (Eventually.frequently (by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hε.ne')) (h'.trans (((isLittleO_pow_id one_lt_two).mono nhdsWithin_le_nhds)))

/-- With no string below, a minimum has the number `0`. -/
theorem not_isSlice_min_index :
    ¬ IsMinimum 1 uprightCircle (-2) 0 0 2 (fun _ => 0)
      (fun j => if j ≤ 1 then -1 else 1) :=
  fun h => Nat.not_succ_le_zero 0 h.1

/-- With no string above, a maximum has the number `0`. -/
theorem not_isSlice_max_index :
    ¬ IsMaximum 1 uprightCircle 0 2 2 0 (fun j => if j ≤ 1 then -1 else 1) (fun _ => 0) :=
  fun h => Nat.not_succ_le_zero 0 h.1

/-- Around height `0` the upright circle consists of two strings. -/
theorem uprightCircle_hasStrings :
    HasStrings uprightCircle 0 (1 / 2) 2 (fun j => if j = 0 then -1 else 1)
      (fun j t => if j = 0 then Circle.exp (π - arcsin t)
        else if j = 1 then Circle.exp (arcsin t) else Circle.exp 0) := by
  have hA : Icc (0 : ℝ) (1 / 2) ⊆ Ioo (-1) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun j hj => ?_, fun z hz => ?_⟩
  · interval_cases j
    · simp only [if_true]
      exact ⟨isString_left hA, by rw [(uprightCircle_exp _).1]; simp⟩
    · simp only [one_ne_zero, if_false, if_true]
      exact ⟨isString_right hA, by rw [(uprightCircle_exp _).1]; simp⟩
  · rcases exp_arcsin_or z with h | h
    · exact ⟨0, two_pos, _, hz, by simpa only [if_true, uprightCircle_apply_two] using h⟩
    · exact ⟨1, one_lt_two, _, hz,
        by simpa only [one_ne_zero, if_false, if_true, uprightCircle_apply_two] using h⟩

/-- The lowest line of a presentation does not jump. -/
theorem cut_zero_ne_jump {K : ParametrizedKnot} (S : SlicedPresentation K 1) :
    S.cut 0 ≠ fun ε => if ε < 1 / 2 then -2 else -3 := by
  intro h
  have hc := (S.continuousOn_cut 0 (Nat.zero_le _)).continuousAt
    (Ioo_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num))
  rw [h] at hc
  have h1 : Tendsto (fun ε : ℝ => if ε < 1 / 2 then (-2 : ℝ) else -3) (𝓝[<] (1 / 2)) (𝓝 (-2)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : ε < 1 / 2)
      rw [if_pos hε])
  have h2 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h1
  norm_num at h2

/-- The gap to the left of the string `3` of strings at the squares. -/
theorem gap_squares (ε : ℝ) : gap (fun _ j => (j : ℝ) ^ 2) 3 ε = 5 := by
  unfold gap
  norm_num

/-- There are parameters: the bound is positive. -/
theorem isEmpty_zero (K : ParametrizedKnot) : IsEmpty (SlicedPresentation K 0) :=
  ⟨fun S => lt_irrefl _ S.ε₀_pos⟩

end ParametrizedKnot.SlicedPresentationSanity
