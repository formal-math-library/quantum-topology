/-
Tests of the cylindrical coordinates of hyperbolic 3-space about a geodesic.
-/
import Canon.Published3.Hyperbolic.CylindricalCoordinates
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Links3.Hyperbolic.Speed

/-!
# Cylindrical coordinates, tested

* The distance of two points in the coordinates, and its infinitesimal form: the metric is
  `dr² + sinh² r dθ² + cosh² r dζ²`.
* The points with `r = 0` form the geodesic from `0` to `∞`, with `ζ` as arc length, and `r` is the
  distance of a point from it.
* A loxodromic isometry with this axis translates `ζ` and adds a constant to `θ`.
-/

namespace Published3.CylindricalCoordinatesSanity

open Filter Topology Hyperbolic Real

/-- The coordinates `(r e^{iθ}, ζ)` give the point `(τ sinh r e^{iθ}, τ)` with
`τ = e^ζ / cosh r`. -/
theorem cylindricalCoordinates_polar (r θ ζ : ℝ) :
    cylindricalCoordinates (r * Complex.exp (θ * Complex.I), ζ) =
      UpperHalfSpace.mk ((exp ζ / cosh r * sinh r : ℝ) * Complex.exp (θ * Complex.I))
        (exp ζ / cosh r) (div_pos (exp_pos _) (cosh_pos _)) := by
  have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = |r| := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs]
  have hc : cosh ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = cosh r := by rw [hn, cosh_abs]
  have hs : ((sinh ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ /
      ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ : ℝ) : ℂ) * (r * Complex.exp (θ * Complex.I)) =
        (sinh r : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [hn, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rcases eq_or_ne r 0 with rfl | h
    · simp
    · rcases abs_choice r with h' | h' <;> rw [h'] <;> simp [h, neg_div_neg_eq]
  refine UpperHalfSpace.ext ?_ (congrArg (fun x => exp ζ / x) hc)
  refine (congrArg₂ (fun (a : ℝ) (b : ℂ) => a * b) (congrArg (fun x => exp ζ / x) hc) hs).trans ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  rfl

/-- The distance `d` of two points with cylindrical coordinates `(r, θ, ζ)` and `(r', θ', ζ')`
satisfies `cosh d = cosh (ζ - ζ') cosh r cosh r' - cos (θ - θ') sinh r sinh r'`. -/
theorem cosh_dist_cylindricalCoordinates (r θ ζ r' θ' ζ' : ℝ) :
    cosh (dist (cylindricalCoordinates (r * Complex.exp (θ * Complex.I), ζ))
      (cylindricalCoordinates (r' * Complex.exp (θ' * Complex.I), ζ'))) =
        cosh (ζ - ζ') * cosh r * cosh r' - cos (θ - θ') * sinh r * sinh r' := by
  have hn : ∀ A B : ℝ, Complex.normSq (A * Complex.exp (θ * Complex.I) -
      B * Complex.exp (θ' * Complex.I)) = A ^ 2 + B ^ 2 - 2 * A * B * cos (θ - θ') := by
    intro A B
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_im, cos_sub]
    linear_combination A ^ 2 * sin_sq_add_cos_sq θ + B ^ 2 * sin_sq_add_cos_sq θ'
  have h1 := cosh_pos r
  have h2 := cosh_pos r'
  have h3 := exp_pos ζ
  have h4 := exp_pos ζ'
  rw [cylindricalCoordinates_polar, cylindricalCoordinates_polar, UpperHalfSpace.cosh_dist,
    UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, hn,
    cosh_eq (ζ - ζ'), neg_sub, exp_sub, exp_sub]
  field_simp
  rw [sinh_sq, sinh_sq]
  ring

/-- The metric in the coordinates is `dr² + sinh² r dθ² + cosh² r dζ²`: the distance from the point
with coordinates `(r, θ, ζ)` to the point `(r + s a, θ + s b, ζ + s c)`, divided by `s`, tends to
the length of the vector `(a, b, c)` in this metric as `s` decreases to `0`. -/
theorem tendsto_dist_div (r θ ζ a b c : ℝ) :
    Tendsto (fun s : ℝ => dist (cylindricalCoordinates (r * Complex.exp (θ * Complex.I), ζ))
      (cylindricalCoordinates ((r + s * a : ℝ) * Complex.exp ((θ + s * b : ℝ) * Complex.I),
        ζ + s * c)) / s) (𝓝[>] 0)
      (𝓝 √(a ^ 2 + sinh r ^ 2 * b ^ 2 + cosh r ^ 2 * c ^ 2)) := by
  refine tendsto_div_of_tendsto_sinh_sq (fun _ => dist_nonneg) (sqrt_nonneg _) ?_
  have hd : ∀ s : ℝ, sinh (dist (cylindricalCoordinates (r * Complex.exp (θ * Complex.I), ζ))
      (cylindricalCoordinates ((r + s * a : ℝ) * Complex.exp ((θ + s * b : ℝ) * Complex.I),
        ζ + s * c)) / 2) ^ 2 = sinh (a / 2 * s) ^ 2 +
          sinh r * sinh (r + s * a) * sin (b / 2 * s) ^ 2 +
            cosh r * cosh (r + s * a) * sinh (c / 2 * s) ^ 2 := by
    intro s
    have h1 := cosh_dist_cylindricalCoordinates r θ ζ (r + s * a) (θ + s * b) (ζ + s * c)
    generalize dist (cylindricalCoordinates _) (cylindricalCoordinates _) = d at h1 ⊢
    have h2 := cosh_two_mul (d / 2)
    have h3 := cosh_two_mul (a / 2 * s)
    have h4 := cosh_two_mul (c / 2 * s)
    have h5 := cos_two_mul' (b / 2 * s)
    have h6 := cosh_sub (r + s * a) r
    rw [cosh_sq', mul_div_cancel₀ _ two_ne_zero] at h2
    rw [cosh_sq', show 2 * (a / 2 * s) = s * a by ring] at h3
    rw [cosh_sq', show 2 * (c / 2 * s) = s * c by ring] at h4
    rw [cos_sq', show 2 * (b / 2 * s) = s * b by ring] at h5
    rw [add_sub_cancel_left, h3] at h6
    rw [sub_add_cancel_left, sub_add_cancel_left, cosh_neg, cos_neg, h2, h4, h5] at h1
    linear_combination h1 / 2 - h6 / 2
  have hl : ∀ (f : ℝ → ℝ) (k : ℝ), HasDerivAt f 1 (k * 0) → f 0 = 0 →
      Tendsto (fun s : ℝ => f (k * s) / s) (𝓝[>] 0) (𝓝 k) := by
    intro f k hf h0
    have h1 : HasDerivAt (fun s => f (k * s)) (1 * (k * 1)) 0 :=
      hf.comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul k)
    rw [one_mul, mul_one] at h1
    refine ((hasDerivAt_iff_tendsto_slope.1 h1).mono_left
      (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).congr fun s => ?_
    rw [slope_def_field, mul_zero, h0, sub_zero, sub_zero]
  have ha := hl sinh (a / 2) (by simpa using hasDerivAt_sinh 0) sinh_zero
  have hb := hl sin (b / 2) (by simpa using hasDerivAt_sin 0) sin_zero
  have hc := hl sinh (c / 2) (by simpa using hasDerivAt_sinh 0) sinh_zero
  have hs : Tendsto (fun s : ℝ => sinh r * sinh (r + s * a)) (𝓝[>] 0)
      (𝓝 (sinh r * sinh (r + 0 * a))) :=
    (by fun_prop : Continuous fun s : ℝ => sinh r * sinh (r + s * a)).continuousAt.mono_left
      nhdsWithin_le_nhds
  have hch : Tendsto (fun s : ℝ => cosh r * cosh (r + s * a)) (𝓝[>] 0)
      (𝓝 (cosh r * cosh (r + 0 * a))) :=
    (by fun_prop : Continuous fun s : ℝ => cosh r * cosh (r + s * a)).continuousAt.mono_left
      nhdsWithin_le_nhds
  have h := ((ha.pow 2).add (hs.mul (hb.pow 2))).add (hch.mul (hc.pow 2))
  have e : (√(a ^ 2 + sinh r ^ 2 * b ^ 2 + cosh r ^ 2 * c ^ 2) / 2) ^ 2 =
      (a / 2) ^ 2 + sinh r * sinh (r + 0 * a) * (b / 2) ^ 2 +
        cosh r * cosh (r + 0 * a) * (c / 2) ^ 2 := by
    rw [div_pow, sq_sqrt (by positivity), zero_mul, add_zero]
    ring
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hd s]
  ring

/-- The points with `r = 0` are those of the geodesic from `0` to `∞`, on which `ζ` is the
logarithm of the height. -/
theorem cylindricalCoordinates_axis (ζ : ℝ) :
    cylindricalCoordinates (0, ζ) = UpperHalfSpace.mk 0 (exp ζ) (exp_pos ζ) := by
  have h := cylindricalCoordinates_polar 0 0 ζ
  rw [Complex.ofReal_zero, zero_mul] at h
  refine h.trans (UpperHalfSpace.ext ?_ ?_)
  · rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, sinh_zero, mul_zero, Complex.ofReal_zero,
      zero_mul]
  · rw [UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, cosh_zero, div_one]

/-- The number `r` is the distance from the geodesic from `0` to `∞`. -/
theorem infDist_cylindricalCoordinates (w : ℂ) (ζ : ℝ) :
    Metric.infDist (cylindricalCoordinates (w, ζ)) {p | p.z = 0} = ‖w‖ := by
  have hd : ∀ ζ' : ℝ, cosh (dist (cylindricalCoordinates (w, ζ)) (cylindricalCoordinates (0, ζ'))) =
      cosh (ζ - ζ') * cosh ‖w‖ := by
    intro ζ'
    have h := cosh_dist_cylindricalCoordinates ‖w‖ (Complex.arg w) ζ 0 0 ζ'
    rwa [Complex.norm_mul_exp_arg_mul_I, Complex.ofReal_zero, zero_mul, sinh_zero, mul_zero,
      sub_zero, cosh_zero, mul_one] at h
  refine le_antisymm ?_ ?_
  · refine (Metric.infDist_le_dist_of_mem (y := cylindricalCoordinates (0, ζ)) ?_).trans_eq ?_
    · rw [cylindricalCoordinates_axis]
      rfl
    · have h := hd ζ
      rw [sub_self, cosh_zero, one_mul] at h
      exact cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (norm_nonneg w)) h
  · refine (Metric.le_infDist ?_).2 fun q hq => ?_
    · exact ⟨UpperHalfSpace.mk 0 1 one_pos, rfl⟩
    · have hq' : q = cylindricalCoordinates (0, log q.t) := by
        rw [cylindricalCoordinates_axis]
        exact UpperHalfSpace.ext hq (exp_log q.t_pos).symm
      have h := hd (log q.t)
      rw [← hq'] at h
      refine (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 (norm_nonneg w))
        (Set.mem_Ici.2 dist_nonneg)).1 ?_
      rw [h]
      exact le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _)

/-- The loxodromic isometry `z ↦ e^c z` about the geodesic from `0` to `∞` adds the real part of
`c` to `ζ` and the imaginary part of `c` to `θ`. -/
theorem affineMatrix_smul_cylindricalCoordinates (c w : ℂ) (ζ : ℝ) :
    affineMatrix c 0 • cylindricalCoordinates (w, ζ) =
      cylindricalCoordinates (Complex.exp (c.im * Complex.I) * w, ζ + c.re) := by
  have hw : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w + c.im : ℝ) * Complex.I) =
      Complex.exp (c.im * Complex.I) * w := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have hc : Complex.exp c = exp c.re * Complex.exp (c.im * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  have h1 := cylindricalCoordinates_polar ‖w‖ (Complex.arg w) ζ
  have h2 := cylindricalCoordinates_polar ‖w‖ (Complex.arg w + c.im) (ζ + c.re)
  rw [Complex.norm_mul_exp_arg_mul_I] at h1
  rw [hw] at h2
  rw [h1, h2]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [affineMatrix_smul_z, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, hc, exp_add,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring
  · rw [affineMatrix_smul_t, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, exp_add]
    ring

end Published3.CylindricalCoordinatesSanity
