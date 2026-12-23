import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.RealBound
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Potential

/-!
# The rate of a q-Pochhammer sum continued across the facets

On the strip the real part of the classical dilogarithm is a height, `termHeight`, plus a bilinear
term.  The height is continuous beyond both ends of the strip, so the same formula gives a
continuous rate of the sum continued across the facets of its range, to be bounded by one-variable
inequalities: the height is convex in the imaginary and concave in the real part over `[0, 1/2]`,
and its derivative in the imaginary part is an arctangent.

## Main definitions

* `VolumeConjecture.Expansion.termHeight`: the height.
* `VolumeConjecture.Expansion.DilogData.upperRate`: the continued rate.

## Main results

* `DilogData.upperRate_eq_re_potential`: on the strip it is the real part of the potential.
* `termHeight_sub_le_midpoint`, `le_termHeight_sub_trapezoid`: bounds of the height by the
  midpoint and by the trapezoid of its derivative.
-/

noncomputable section

open Complex Set Canon.QuantumDilog
open WRT.FigureEightAsymptotics (height continuousOn_height height_neg height_pi_sub
  convexOn_height strictConcaveOn_height hasDerivAt_height_snd hasDerivAt_arg_sin)
open scoped Real

namespace VolumeConjecture.Expansion

/-- The height of the classical dilogarithm at `a + b i`. -/
def termHeight (a b : ℝ) : ℝ := height (π * a) (π * b) / (2 * π)

variable {a b s : ℝ}

/-- On the real line the height is Lobachevsky's function. -/
theorem termHeight_zero_right (a : ℝ) :
    termHeight a 0 = Canon.lobachevsky (π * a) / π := by
  rw [termHeight, mul_zero, WRT.FigureEightAsymptotics.height_zero_right,
    show Canon.lobachevsky (π * a) = Hyperbolic.lobachevsky (π * a) from rfl]
  field_simp

/-- Over the strip the real part of the dilogarithm is the height plus a bilinear term. -/
theorem re_dilog_sub_half (h₀ : 0 < a) (h₁ : a < 1) (b : ℝ) :
    (dilog (a + b * I) - dilog (1 / 2)).re = termHeight a b + π * (a - 1 / 2) * b := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := WRT.FigureEightAsymptotics.re_lob_add_mul_I (mul_pos Real.pi_pos h₀)
    (by nlinarith [Real.pi_pos] : π * a < π) (π * b)
  rw [WRT.FigureEightAsymptotics.lob, show (((π * a : ℝ) : ℂ) + ((π * b : ℝ) : ℂ) * I) / π =
    a + b * I by push_cast; field_simp] at h
  rw [termHeight, ← h]
  simp [pow_two]
  field_simp
  ring

/-- The height is even in the imaginary part. -/
theorem termHeight_neg (ha : a ∈ Icc 0 1) (b : ℝ) : termHeight a (-b) = termHeight a b := by
  rw [termHeight, termHeight, mul_neg, height_neg ⟨mul_nonneg Real.pi_pos.le ha.1,
    mul_le_of_le_one_right Real.pi_pos.le ha.2⟩]

/-- The height changes sign under `a ↦ 1 - a`. -/
theorem termHeight_one_sub (ha : a ∈ Icc 0 1) (b : ℝ) :
    termHeight (1 - a) b = -termHeight a b := by
  rw [termHeight, termHeight, mul_one_sub, height_pi_sub ⟨mul_nonneg Real.pi_pos.le ha.1,
    mul_le_of_le_one_right Real.pi_pos.le ha.2⟩, neg_div]

/-- The argument of the sine left of the imaginary axis. -/
theorem arg_sin_neg_left {x u : ℝ} (hx : x ∈ Icc 0 (π / 2)) (hu : 0 < u) (hx' : x < π / 2) :
    arg (Complex.sin ((-x : ℝ) + u * I)) = π - arg (Complex.sin (x + u * I)) := by
  have e : Complex.sin ((-x : ℝ) + u * I) = -Complex.sin (x + (-u : ℝ) * I) := by
    rw [← Complex.sin_neg]
    congr 1
    push_cast
    ring
  have him : 0 < (Complex.sin (x + u * I)).im := by
    rw [WRT.FigureEightAsymptotics.im_sin_add_mul_I]
    exact mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx'⟩)
      (Real.sinh_pos_iff.2 hu)
  have hneg : (Complex.sin (x + (-u : ℝ) * I)).im < 0 := by
    rw [WRT.FigureEightAsymptotics.im_sin_add_mul_I] at him ⊢
    rw [Real.sinh_neg]
    linarith
  rw [e, arg_neg_eq_arg_add_pi_of_im_neg hneg,
    WRT.FigureEightAsymptotics.arg_sin_neg ⟨hx.1, by linarith [Real.pi_pos]⟩]
  ring

/-- The height left of the imaginary axis. -/
theorem termHeight_neg_left (ha : a ∈ Ico 0 (1 / 2)) (b : ℝ) :
    termHeight (-a) b = π * |b| - termHeight a b := by
  set x := π * a
  have hx : x ∈ Icc 0 (π / 2) := ⟨mul_nonneg Real.pi_pos.le ha.1,
    by nlinarith [Real.pi_pos, ha.2]⟩
  have hx' : x < π / 2 := by nlinarith [Real.pi_pos, ha.2]
  have key : ∀ s : ℝ, 0 ≤ s → height (-x) s + height x s = 2 * π * s := fun s hs => by
    rw [height, height, Hyperbolic.lobachevsky_neg]
    have : ∫ u in (0 : ℝ)..s, 2 * arg (Complex.sin ((-x : ℝ) + u * I)) =
        ∫ u in (0 : ℝ)..s, (2 * π - 2 * arg (Complex.sin (x + u * I))) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
      rw [uIoc_of_le hs] at hu
      rw [arg_sin_neg_left hx hu.1 hx']
      ring
    rw [this, intervalIntegral.integral_sub intervalIntegrable_const
      (WRT.FigureEightAsymptotics.intervalIntegrable_arg_sin x 0 s),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have heven : ∀ s : ℝ, height (-x) (-s) = height (-x) s := fun s => by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
      (fun u : ℝ => 2 * arg (Complex.sin ((-x : ℝ) + u * I)))
    rw [neg_zero] at h
    rw [height, height, intervalIntegral.integral_symm (-s) 0, ← h,
      ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with u hu _
    have hne : arg (Complex.sin ((-x : ℝ) + u * I)) ≠ π := fun h => by
      have := (arg_eq_pi_iff.1 h).2
      rw [WRT.FigureEightAsymptotics.im_sin_add_mul_I] at this
      rcases mul_eq_zero.1 this with h | h
      · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hx.1, Real.pi_pos]⟩).ne' h
      · exact hu (Real.sinh_eq_zero.1 h)
    rw [show ((-x : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I = starRingEnd ℂ ((-x : ℝ) + u * I) by simp,
      Complex.sin_conj, arg_conj, if_neg hne]
    ring
  have habs : height (-x) (π * b) + height x (π * b) = 2 * π * (π * |b|) := by
    rcases le_total 0 b with h | h
    · rw [abs_of_nonneg h]; exact key _ (mul_nonneg Real.pi_pos.le h)
    · rw [abs_of_nonpos h, ← key (π * -b) (mul_nonneg Real.pi_pos.le (by linarith)), mul_neg,
        heven, height_neg ⟨hx.1, by linarith [Real.pi_pos]⟩]
  rw [termHeight, termHeight, mul_neg, eq_sub_iff_add_eq, ← add_div, habs]
  field_simp

/-- The height is jointly continuous beyond the strip. -/
theorem continuousOn_termHeight :
    ContinuousOn (fun z : ℝ × ℝ => termHeight z.1 z.2) (Ioo (-(1 / 2)) (3 / 2) ×ˢ univ) :=
  (continuousOn_height.comp (f := fun z : ℝ × ℝ => (π * z.1, π * z.2)) (by fun_prop) fun z hz =>
    ⟨⟨by nlinarith [hz.1.1, Real.pi_pos], by nlinarith [hz.1.2, Real.pi_pos]⟩,
      mem_univ _⟩).div_const _

/-- Over `[0, 1/2]` the height is convex in the imaginary part. -/
theorem convexOn_termHeight (ha : a ∈ Icc 0 (1 / 2)) : ConvexOn ℝ univ (termHeight a) := by
  have h := (convexOn_height (x := π * a) ⟨mul_nonneg Real.pi_pos.le ha.1,
    by nlinarith [Real.pi_pos, ha.2]⟩).comp_linearMap (LinearMap.mul ℝ ℝ π)
  rw [preimage_univ] at h
  refine (h.smul (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 2 * π))).congr fun u _ => ?_
  simp [termHeight, div_eq_inv_mul]

/-- The derivative of the height in the imaginary part. -/
theorem hasDerivAt_termHeight_snd (h₀ : 0 < a) (h₁ : a < 1) (b : ℝ) :
    HasDerivAt (termHeight a) (arg (Complex.sin ((π * a : ℝ) + (π * b : ℝ) * I))) b := by
  refine (((hasDerivAt_height_snd (mul_pos Real.pi_pos h₀)
    (mul_lt_of_lt_one_right Real.pi_pos h₁) (π * b)).comp b
      ((hasDerivAt_id b).const_mul π)).div_const (2 * π)).congr_deriv ?_
  field_simp

/-- Over `(0, 1/2)` the argument of the sine is concave in the nonnegative imaginary part. -/
theorem concaveOn_arg_sin (ha : a ∈ Ioo 0 (1 / 2)) :
    ConcaveOn ℝ (Ici 0) fun u => arg (Complex.sin ((π * a : ℝ) + (π * u : ℝ) * I)) := by
  have h₀ := mul_pos Real.pi_pos ha.1
  have h₁ : π * a < π := mul_lt_of_lt_one_right Real.pi_pos (by linarith [ha.2])
  have hf' : ∀ u, HasDerivAt (fun u => arg (Complex.sin ((π * a : ℝ) + (π * u : ℝ) * I)))
      ((Complex.cot ((π * a : ℝ) + (π * u : ℝ) * I)).re * π) u :=
    fun u => (hasDerivAt_arg_sin h₀ h₁ (π * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul π)
  have hanti : AntitoneOn (fun u => (Complex.cot ((π * a : ℝ) + (π * u : ℝ) * I)).re * π)
      (Ici 0) := fun u hu v _ huv => by
    have hu' : (0 : ℝ) ≤ π * u := mul_nonneg Real.pi_pos.le hu
    have hs := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
    have hc := Real.cos_nonneg_of_mem_Icc (x := π * a)
      ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos, ha.2]⟩
    simp only [WRT.FigureEightAsymptotics.re_cot_add_mul_I]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_nonneg hs.le hc)
      (by positivity) ?_) Real.pi_pos.le
    have h : Real.sinh (π * u) ≤ Real.sinh (π * v) :=
      Real.sinh_le_sinh.2 (mul_le_mul_of_nonneg_left huv Real.pi_pos.le)
    nlinarith [Real.sinh_nonneg_iff.2 hu']
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun u _ => (hf' u).continuousAt.continuousWithinAt)
    (fun u _ => (hf' u).differentiableAt.differentiableWithinAt) ?_
  rw [funext fun u => (hf' u).deriv]
  exact hanti.mono interior_subset

/-- Over `(0, 1/2)` the increase of the height on an interval of imaginary parts is at most the
length times the derivative at the midpoint. -/
theorem termHeight_sub_le_midpoint {c v : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) (hv : 0 ≤ v) (hvc : v ≤ c) :
    termHeight a (c + v) - termHeight a (c - v) ≤
      2 * v * arg (Complex.sin ((π * a : ℝ) + (π * c : ℝ) * I)) := by
  set f : ℝ → ℝ := fun u => arg (Complex.sin ((π * a : ℝ) + (π * u : ℝ) * I)) with hf
  set g : ℝ → ℝ := fun t => termHeight a (c + t) - termHeight a (c - t) - 2 * t * f c
  have hg : ∀ t, HasDerivAt g (f (c + t) + f (c - t) - 2 * f c) t := fun t => by
    have hlt : a < 1 := by linarith [ha.2]
    refine ((((hasDerivAt_termHeight_snd ha.1 hlt _).comp t ((hasDerivAt_id t).const_add _)).sub
      ((hasDerivAt_termHeight_snd ha.1 hlt _).comp t ((hasDerivAt_id t).const_sub _))).sub
        (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (f c))).congr_deriv ?_
    simp [hf]
  have hgm : AntitoneOn g (Icc 0 v) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt) (fun t _ => (hg t).hasDerivWithinAt)
      fun t ht => ?_
    have ht := interior_subset ht
    have h := (concaveOn_arg_sin ha).2 (show c + t ∈ Ici (0 : ℝ) from by simp; linarith [ht.1])
      (show c - t ∈ Ici (0 : ℝ) from by simp; linarith [ht.2])
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * (c + t) + 1 / 2 * (c - t) = c by ring] at h
    linarith
  have h := hgm (left_mem_Icc.2 hv) (right_mem_Icc.2 hv) hv
  simp only [g, add_zero, sub_zero, mul_zero, zero_mul, sub_self] at h
  linarith

/-- Over `(0, 1/2)` the increase of the height on an interval of imaginary parts is at least the
length times the mean of the derivatives at the ends. -/
theorem le_termHeight_sub_trapezoid {c d : ℝ} (ha : a ∈ Ioo 0 (1 / 2)) (hc : 0 ≤ c) (hcd : c ≤ d) :
    (d - c) * (arg (Complex.sin ((π * a : ℝ) + (π * c : ℝ) * I)) +
        arg (Complex.sin ((π * a : ℝ) + (π * d : ℝ) * I))) / 2 ≤
      termHeight a d - termHeight a c := by
  set f : ℝ → ℝ := fun u => arg (Complex.sin ((π * a : ℝ) + (π * u : ℝ) * I))
  rcases hcd.eq_or_lt with rfl | hlt
  · simp
  set s := (f d - f c) / (d - c)
  set g : ℝ → ℝ := fun u => termHeight a u - (f c * (u - c) + s * (u - c) ^ 2 / 2)
  have hg : ∀ u, HasDerivAt g (f u - (f c + s * (u - c))) u := fun u => by
    refine ((hasDerivAt_termHeight_snd ha.1 (by linarith [ha.2]) u).sub
      ((((hasDerivAt_id u).sub_const c).const_mul (f c)).add
        (((((hasDerivAt_id u).sub_const c).pow 2).const_mul s).div_const 2))).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, f]
    ring
  have hgm : MonotoneOn g (Icc c d) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u _ => (hg u).hasDerivWithinAt)
      fun u hu => ?_
    have hu := interior_subset hu
    have hl : 0 < d - c := sub_pos.2 hlt
    have h := (concaveOn_arg_sin ha).2 (show c ∈ Ici (0 : ℝ) from hc)
      (show d ∈ Ici (0 : ℝ) from hc.trans hcd)
      (div_nonneg (sub_nonneg.2 hu.2) hl.le) (div_nonneg (sub_nonneg.2 hu.1) hl.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at h
    rw [show (d - u) / (d - c) * c + (u - c) / (d - c) * d = u by field_simp; ring] at h
    refine sub_nonneg.2 (le_of_eq_of_le ?_ h)
    simp only [s, f]
    field_simp
    ring
  have h := hgm (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd) hcd
  simp only [g, sub_self, mul_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_zero] at h
  have e : s * (d - c) ^ 2 = (f d - f c) * (d - c) := by
    simp only [s]
    field_simp
  linarith

/-- A tangent bound of the height in the real part over `[0, 1/2]`. -/
theorem termHeight_le_tangent {p : ℝ} (hp : p ∈ Ioo 0 (1 / 2)) (ha : a ∈ Icc 0 (1 / 2)) (b : ℝ) :
    termHeight a b ≤ termHeight p b -
      Real.log (4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * b) ^ 2)) / 2 * (a - p) := by
  have hmem : ∀ c ∈ Icc (0 : ℝ) (1 / 2), π * c ∈ Icc 0 (π / 2) := fun c hc =>
    ⟨mul_nonneg Real.pi_pos.le hc.1, by nlinarith [Real.pi_pos, hc.2]⟩
  set d := -Real.log (4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * b) ^ 2)) with hd
  have hconv : ConvexOn ℝ (Icc 0 (π / 2)) fun y => -height y (π * b) :=
    (strictConcaveOn_height (π * b)).concaveOn.neg
  have hder : HasDerivAt (fun y => -height y (π * b)) (-d) (π * p) :=
    (WRT.FigureEightAsymptotics.hasDerivAt_height_fst (mul_pos Real.pi_pos hp.1)
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith [hp.2])) (π * b)).neg
  have key : height (π * a) (π * b) ≤ height (π * p) (π * b) + d * (π * a - π * p) := by
    rcases lt_trichotomy a p with h | h | h
    · have h' := hconv.slope_le_of_hasDerivAt (hmem a ha) (hmem p (Ioo_subset_Icc_self hp))
        (mul_lt_mul_of_pos_left h Real.pi_pos) hder
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 (mul_lt_mul_of_pos_left h Real.pi_pos))] at h'
      linarith
    · simp [h]
    · have h' := hconv.le_slope_of_hasDerivAt (hmem p (Ioo_subset_Icc_self hp)) (hmem a ha)
        (mul_lt_mul_of_pos_left h Real.pi_pos) hder
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 (mul_lt_mul_of_pos_left h Real.pi_pos))] at h'
      linarith
  rw [termHeight, termHeight, div_le_iff₀ (by positivity)]
  have e : height (π * p) (π * b) + d * (π * a - π * p) =
      (height (π * p) (π * b) / (2 * π) -
        Real.log (4 * (Real.sin (π * p) ^ 2 + Real.sinh (π * b) ^ 2)) / 2 * (a - p)) * (2 * π) := by
    rw [hd]
    field_simp
    ring
  linarith

namespace DilogData

variable {n : ℕ} (D : DilogData n)

/-- The rate of the sum continued across the facets. -/
def upperRate (z : Fin n → ℂ) : ℝ :=
  -∑ j, ((D.term j).sign : ℝ) * termHeight ((D.term j).arg z).re ((D.term j).arg z).im +
    D.slope (fun i => (z i).re) fun i => (z i).im

/-- On the strip the continued rate is the real part of the potential. -/
theorem upperRate_eq_re_potential {z : Fin n → ℂ} (hz : z ∈ D.domain) :
    D.upperRate z = (D.potential z).re := by
  have hz' : complexPoint (fun i => (z i).re) (fun i => (z i).im) = z := by
    funext i
    simp [re_add_im]
  have harg : ∀ j, ((D.term j).arg z).re = (D.term j).realArg (fun i => (z i).re) ∧
      ((D.term j).arg z).im = (D.term j).dir fun i => (z i).im := fun j => by
    have h := (D.term j).arg_complexPoint (fun i => (z i).re) fun i => (z i).im
    rw [hz'] at h
    constructor <;> simp [h]
  have hd : ∀ j, (dilog ((D.term j).arg z) - dilog (1 / 2)).re =
      termHeight ((D.term j).arg z).re ((D.term j).arg z).im +
        π * (((D.term j).arg z).re - 1 / 2) * ((D.term j).arg z).im := fun j => by
    have h := re_dilog_sub_half (hz j).1 (hz j).2 ((D.term j).arg z).im
    rwa [re_add_im] at h
  rw [potential, add_re, neg_re, Complex.re_sum, upperRate, slope]
  have hs : ∀ j, (((D.term j).sign : ℂ) * (dilog ((D.term j).arg z) - dilog (1 / 2))).re =
      ((D.term j).sign : ℝ) * termHeight ((D.term j).arg z).re ((D.term j).arg z).im +
        ((D.term j).sign : ℝ) * (π * ((D.term j).realArg (fun i => (z i).re) - 1 / 2) *
          (D.term j).dir fun i => (z i).im) := fun j => by
    rw [← ofReal_intCast, re_ofReal_mul, hd, mul_add, (harg j).1, (harg j).2]
  simp only [hs, Finset.sum_add_distrib]
  simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  ring_nf
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  ring_nf

/-- The continued rate is continuous where the arguments lie in `(-1/2, 3/2)`. -/
theorem continuousOn_upperRate :
    ContinuousOn D.upperRate
      {z | ∀ j, ((D.term j).arg z).re ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)} := by
  have hc : ∀ j, Continuous (D.term j).arg := fun j => (D.term j).differentiable_arg.continuous
  refine (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    (continuousOn_termHeight.comp (f := fun z => (((D.term j).arg z).re, ((D.term j).arg z).im))
      ((continuous_re.comp (hc j)).prodMk (continuous_im.comp (hc j))).continuousOn
      fun z (hz : z ∈ {z | ∀ j, ((D.term j).arg z).re ∈ Ioo (-(1 / 2) : ℝ) (3 / 2)}) =>
        ⟨hz j, mem_univ _⟩)).neg.add (Continuous.continuousOn ?_)
  unfold slope DilogTerm.realArg DilogTerm.dir
  fun_prop

end DilogData

end VolumeConjecture.Expansion

end
