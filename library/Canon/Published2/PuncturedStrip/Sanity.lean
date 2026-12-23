import Canon.FloerAnalysis.SobolevStrip.Sanity
import Canon.Lemmas.Links2.PuncturedStrip.Metric
import Canon.Lemmas.Links2.StripEnd
import Canon.Published2.PuncturedStrip
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Tests for Sobolev sections on a strip with boundary punctures

* `hasStripLikeEnds_origin`: the metric `|dz| / (π |z|)` near the puncture at the origin.
* `exists_hasStripLikeEnds`: there is a metric with strip-like ends for any punctures.
* `not_hasStripLikeEnds_one`, `not_hasStripLikeEnds_wide`, `not_hasStripLikeEnds_max`: the flat
  metric has no strip-like end at a puncture, an end of width `π` is none, and a metric that is not
  smooth is none.
* `tendsto_mul_dist`: the ends have width one.
* `area_image_stripEnd`: the ends are isometric to half-infinite strips of width one.
* `exists_exponentialWeight`, `stripWeight`: exponential weights with any exponents, and the weight
  on the strip that is given by a smooth function `τ` with `τ t = |t|` for `1 ≤ |t|`.
* `not_exponentialWeight_sq`, `not_exponentialWeight_abs`: the function `e^(t²)` is no exponential
  weight, and `e^|t|` is none, since it is not smooth.
* `exists_sections_equiv`: the sections do not depend on the metric with strip-like ends.
* `toLp_mem_sections_weight`: a `C^1` map whose product with the weight is of class `W^{1,p}` is a
  section if and only if it satisfies the boundary conditions.
* `exists_mem_const`, `not_mem_const`: the constant maps are sections for a negative weight, and not
  without a weight.
* `toLp_mem_sections_empty`: without punctures and without weight the sections are those on the
  strip.
* `exists_mem_sections`: a `C^1` map with compact support that vanishes at the punctures and
  satisfies the boundary conditions is a section.
* `eq_zero_of_memLp`: sections that are continuous at a puncture vanish there.
* `boundary_values_of_mem`: the boundary conditions hold off the punctures. -/

noncomputable section

namespace Published2.PuncturedStrip.Sanity

open FloerAnalysis MeasureTheory Set StripEnd StripModel Filter Topology
open scoped ENNReal Real ContDiff

variable {P₀ P₁ : Finset ℝ} {ρ ρ' : ℝ × ℝ → ℝ}

/-- **The ends have width one**: near a puncture `ζ` the conformal factor is asymptotic to
`1 / (π |z - ζ|)`. -/
theorem tendsto_mul_dist (hρ : HasStripLikeEnds P₀ P₁ ρ) {ζ : ℂ}
    (hζ : (ζ.re, ζ.im) ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ (P₁ : Set ℝ)) :
    Tendsto (fun z : ℂ => π * dist z ζ * ρ (z.re, z.im))
      (𝓝[{z | (z.re, z.im) ∈ domain P₀ P₁}] ζ) (𝓝 1) := by
  obtain ⟨w, hw, h0, h1, h⟩ := hρ.exists_coordinate ζ hζ
  have hs : {z : ℂ | (z.re, z.im) ∈ domain P₀ P₁} ⊆ {ζ}ᶜ := fun z hz h => hz.2 (h ▸ hζ)
  have h2 := ((hw.tendsto_mul_logDeriv_simple_zero h0 h1).norm.mono_left (nhdsWithin_mono ζ hs))
  rw [norm_one] at h2
  refine h2.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with z h hz
  rw [h.2 hz, norm_mul, logDeriv_apply, norm_div, dist_eq_norm]
  field_simp

/-- The metric that is `|dz| / (π |z|)` near the puncture at the origin and flat away from it has
strip-like ends. -/
theorem hasStripLikeEnds_origin (χ : ContDiffBump (0 : ℂ)) :
    HasStripLikeEnds {0} ∅ fun x => Real.exp
      (-(χ (Complex.equivRealProd.symm x) * Real.log (π * ‖Complex.equivRealProd.symm x‖))) where
  contDiffOn := by
    refine ((χ.contDiff.comp Complex.equivRealProdCLM.symm.contDiff).contDiffOn.mul
      (ContDiffOn.log (contDiffOn_const.mul
        (Complex.equivRealProdCLM.symm.contDiff.contDiffOn.norm ℝ fun x hx h => ?_))
        fun x hx h => ?_)).neg.exp
    all_goals
      have h0 : x = 0 := by simpa using h
      exact hx.2 (.inl (by rw [h0]; exact ⟨rfl, by simp⟩))
  pos _ _ := Real.exp_pos _
  exists_coordinate ζ hζ := by
    obtain rfl : ζ = 0 := by
      simp only [Finset.coe_singleton, Finset.coe_empty, prod_empty, union_empty, mem_prod,
        mem_singleton_iff] at hζ
      exact Complex.ext hζ.1 hζ.2
    refine ⟨fun z => -Complex.I * z, by fun_prop, by simp, by simp, ?_⟩
    filter_upwards [χ.eventuallyEq_one] with z hz
    refine ⟨fun h => by simpa using h, fun hzd => ?_⟩
    have h0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hzd.2 (.inl (by simp [h]))
    have h1 : Complex.equivRealProd.symm (z.re, z.im) = z :=
      Complex.equivRealProd.symm_apply_apply z
    rw [h1, hz, Pi.one_apply, one_mul, Real.exp_neg, Real.exp_log (mul_pos Real.pi_pos h0)]
    simp
  eventually_eq_one := by
    have h := hasCompactSupport_iff_eventuallyEq.1 χ.hasCompactSupport
    rw [coclosedCompact_eq_cocompact] at h
    filter_upwards
      [Complex.equivRealProdCLM.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact h] with x hx _
    have h1 : χ (Complex.equivRealProd.symm x) = 0 := hx
    rw [h1, zero_mul, neg_zero, Real.exp_zero]

/-- For any punctures there is a metric with strip-like ends. -/
theorem exists_hasStripLikeEnds (P₀ P₁ : Finset ℝ) : ∃ ρ, HasStripLikeEnds P₀ P₁ ρ :=
  (PuncturedStrip.exists_hasStripLikeEnds P₀ P₁).imp fun _ h => h.1

/-- The conformal factor on the real axis, near a puncture at the origin. -/
theorem tendsto_mul_origin (hρ : HasStripLikeEnds {0} ∅ ρ) :
    Tendsto (fun t : ℝ => π * t * ρ (t, 0)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0)
      (𝓝[{z : ℂ | (z.re, z.im) ∈ domain {0} ∅}] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    simp [domain, ht.1.le, ht.2.le, ht.1.ne']
  refine ((tendsto_mul_dist hρ (ζ := 0) (by simp)).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [abs_of_pos (mem_Ioi.1 ht)]

/-- The flat metric has no strip-like end at a puncture. -/
theorem not_hasStripLikeEnds_one : ¬ HasStripLikeEnds {0} ∅ fun _ => 1 := fun h =>
  zero_ne_one (tendsto_nhds_unique (Continuous.tendsto' (by fun_prop) 0 0 (by simp) |>.mono_left
    nhdsWithin_le_nhds) (tendsto_mul_origin h))

/-- An end of width `π` is not strip-like. -/
theorem not_hasStripLikeEnds_wide (h : ∀ᶠ t in 𝓝[>] 0, ρ (t, 0) = t⁻¹) :
    ¬ HasStripLikeEnds {0} ∅ ρ := fun hρ => by
  have h1 : Tendsto (fun _ : ℝ => π) (𝓝[>] 0) (𝓝 1) := by
    refine (tendsto_mul_origin hρ).congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with t h ht
    rw [h, mul_inv_cancel_right₀ (ne_of_gt ht)]
  linarith [tendsto_nhds_unique h1 tendsto_const_nhds, Real.two_le_pi]

/-- The metric that is `|dz| / (π |z|)` up to the distance `1 / π` and flat from there on is not
smooth, so it has no strip-like ends. -/
theorem not_hasStripLikeEnds_max :
    ¬ HasStripLikeEnds {0} ∅ fun x => max 1 (π * ‖Complex.equivRealProd.symm x‖)⁻¹ := fun h => by
  have h0 : π⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Real.two_le_pi])⟩
  have h1 : DifferentiableAt ℝ (fun t : ℝ => max 1 (π * t)⁻¹) π⁻¹ := by
    have h2 := ((h.contDiffOn.differentiableOn (by simp)).comp (f := fun t : ℝ => (t, (0 : ℝ)))
      (by fun_prop) fun t (ht : t ∈ Ioo (0 : ℝ) 1) => ⟨⟨⟨ht.1.le, ht.2.le⟩, trivial⟩, by
        simp [ht.1.ne']⟩).differentiableAt (Ioo_mem_nhds h0.1 h0.2)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h0.1] with t ht
    simp [abs_of_pos (mem_Ioi.1 ht)]
  have h2 : deriv (fun t : ℝ => max 1 (π * t)⁻¹) π⁻¹ = 0 := by
    refine IsLocalMin.deriv_eq_zero (.of_forall fun t => ?_)
    dsimp only
    rw [mul_inv_cancel₀ Real.pi_ne_zero, inv_one, max_self]
    exact le_max_left _ _
  have h3 : HasDerivWithinAt (fun t : ℝ => max 1 (π * t)⁻¹) (-π) (Iic π⁻¹) π⁻¹ := by
    have h4 := ((hasDerivAt_id π⁻¹).const_mul π).inv (by simp)
    have h5 : HasDerivWithinAt (fun t : ℝ => (π * t)⁻¹) (-π) (Iic π⁻¹) π⁻¹ := by
      refine (h4.congr_deriv ?_).hasDerivWithinAt
      simp
    refine h5.congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0.1)]
      with t ht ht'
    refine max_eq_right ((one_le_inv₀ (mul_pos Real.pi_pos ht')).2 ?_)
    exact (mul_le_mul_of_nonneg_left ht Real.pi_pos.le).trans_eq (mul_inv_cancel₀ Real.pi_ne_zero)
  have h4 := (uniqueDiffWithinAt_Iic π⁻¹).eq_deriv _ (h2 ▸ h1.hasDerivAt).hasDerivWithinAt h3
  linarith [Real.pi_pos]

/-- Without punctures the flat metric has strip-like ends. -/
theorem hasStripLikeEnds_empty : HasStripLikeEnds ∅ ∅ fun _ => 1 where
  contDiffOn := contDiffOn_const
  pos _ _ := one_pos
  exists_coordinate ζ hζ := by simp at hζ
  eventually_eq_one := .of_forall fun _ _ => rfl

/-- Without punctures the domain is the closed strip, with the Lebesgue measure. -/
theorem area_empty : area ∅ ∅ (fun _ => 1) = volume.restrict strip := by
  simp [area, domain]

/-- A metric that is not the flat one far up has no strip-like ends. -/
theorem not_hasStripLikeEnds_two : ¬ HasStripLikeEnds ∅ ∅ fun _ => 2 := fun h => by
  have h1 : Tendsto (fun t : ℝ => ((0, t) : ℝ × ℝ)) atTop (cocompact (ℝ × ℝ)) :=
    (Isometry.isClosedEmbedding (by simp [Isometry, Prod.edist_eq])).tendsto_cocompact.mono_left
      atTop_le_cocompact
  obtain ⟨t, ht⟩ := (h1.eventually h.eventually_eq_one).exists
  exact absurd (ht (by simp [domain])) (by norm_num)

theorem norm_equivRealProd_symm {x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (h : x.1 ^ 2 + x.2 ^ 2 = r ^ 2) :
    ‖Complex.equivRealProd.symm x‖ = r := by
  rw [Complex.equivRealProd_symm_apply, Complex.norm_add_mul_I, h, Real.sqrt_sq hr.le]

theorem mapsTo_stripEnd : MapsTo stripEnd (Icc 0 1 ×ˢ Ici 0) (domain {0} ∅) := by
  intro x hx
  have h := sq_add_sq_stripEnd x
  refine ⟨⟨⟨stripEnd_fst_nonneg hx.1, ?_⟩, trivial⟩, ?_⟩
  · nlinarith [radius_pos x, pi_mul_radius_le hx.2, Real.two_le_pi, sq_nonneg (stripEnd x).2]
  · rintro (h1 | h1)
    · rw [show (stripEnd x).1 = 0 from h1.1, show (stripEnd x).2 = 0 by simpa using h1.2] at h
      nlinarith [radius_pos x]
    · simpa using h1.2

/-- **The ends are strip-like.** The half disc of radius `1 / π` about a puncture is a half-infinite
strip of width one. -/
theorem area_image_stripEnd {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hA' : A ⊆ Icc 0 1 ×ˢ Ici 0) :
    area {0} ∅ (fun x => (π * ‖Complex.equivRealProd.symm x‖)⁻¹) (stripEnd '' A) =
      volume A := by
  have h : A ⊆ Icc 0 1 ×ˢ univ := hA'.trans (prod_mono le_rfl (subset_univ _))
  have hm := measurableSet_image_stripEnd hA h
  rw [area, withDensity_apply _ hm, Measure.restrict_restrict hm,
    inter_eq_left.2 (mapsTo_stripEnd.mono_left hA').image_subset, setLIntegral_image_stripEnd hA h,
    ← setLIntegral_one]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  rw [norm_equivRealProd_symm (radius_pos x) (sq_add_sq_stripEnd x),
    ← ENNReal.ofReal_mul (sq_nonneg _), mul_div_cancel₀ _ Real.pi_ne_zero, ← mul_pow,
    mul_inv_cancel₀ (Real.exp_ne_zero _), one_pow, ENNReal.ofReal_one]

/-- The part of the end between the lengths one and two has area one. -/
theorem area_half_annulus :
    area {0} ∅ (fun x => (π * ‖Complex.equivRealProd.symm x‖)⁻¹)
      (stripEnd '' (Icc 0 1 ×ˢ Icc 1 2)) = 1 := by
  rw [area_image_stripEnd (measurableSet_Icc.prod measurableSet_Icc)
    (prod_mono le_rfl fun t ht => zero_le_one.trans ht.1), Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

/-- The part of the strip near a puncture has infinite area. -/
theorem area_square :
    area {0} ∅ (fun x => (π * ‖Complex.equivRealProd.symm x‖)⁻¹)
      (Icc 0 1 ×ˢ Icc (-1) 1) = ⊤ := by
  have h : stripEnd '' (Icc 0 1 ×ˢ Ici 0) ⊆ Icc 0 1 ×ˢ Icc (-1) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(mapsTo_stripEnd hx).1.1, abs_le.1 (abs_le_one_iff_mul_self_le_one.2 ?_)⟩
    have h1 : Real.exp (-(π * x.2)) / π ≤ 1 := by
      nlinarith [radius_pos x, pi_mul_radius_le hx.2, Real.two_le_pi]
    nlinarith [sq_add_sq_stripEnd x, sq_nonneg (stripEnd x).1, radius_pos x]
  refine top_unique ((measure_mono h).trans' ?_)
  rw [area_image_stripEnd (measurableSet_Icc.prod measurableSet_Ici) le_rfl, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

variable {V : Type*} [NormedAddCommGroup V]

/-- A map of class `L^p` for the area of a metric with strip-like ends, `p < ∞`, that is continuous
at a puncture vanishes there, since the ends have infinite area. -/
theorem eq_zero_of_memLp (hρ : HasStripLikeEnds {0} ∅ ρ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {f : ℝ × ℝ → V} (h : MemLp f p (area {0} ∅ ρ)) (hf : ContinuousWithinAt f strip 0) :
    f 0 = 0 := by
  obtain ⟨K, hK⟩ := (isStripLike_factor {0} ∅).exists_le_mul hρ.isStripLike
  replace h : MemLp f p (area {0} ∅ fun x => (π * ‖Complex.equivRealProd.symm x‖)⁻¹) := by
    refine h.of_measure_le_smul ENNReal.coe_ne_top (area_le_of_le (K := K) (fun x hx => ?_)
      fun x hx => (le_trans ?_ (hK x hx)))
    · refine inv_pos.2 (mul_pos Real.pi_pos (norm_pos_iff.2 fun h => hx.2 (.inl ?_)))
      have h0 : x = (0, 0) := by simpa using congrArg Complex.equivRealProd h
      simp [h0]
    · refine le_of_eq_of_le ?_ (le_max_right _ _)
      simp [punctures]
  by_contra h0
  have hc : 0 < ‖f 0‖₊ / 2 := half_pos (nnnorm_pos.2 h0)
  have h1 := hf.nnnorm.eventually (lt_mem_nhds (half_lt_self (nnnorm_pos.2 h0)))
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨T, hT, hT0⟩ : ∃ T : ℝ, Real.exp (-(π * T)) / π < δ ∧ 0 ≤ T := by
    have h4 : Tendsto (fun T : ℝ => Real.exp (-(π * T)) / π) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).div_const π
    exact ((h4.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 0)).exists
  have h3 : stripEnd '' (Icc 0 1 ×ˢ Ici T) ⊆ {x | ‖f 0‖₊ / 2 ≤ ‖f x‖₊} := by
    rintro _ ⟨x, hx, rfl⟩
    have h4 : Real.exp (-(π * x.2)) / π < δ := hT.trans_le' (by
      have : T ≤ x.2 := hx.2
      gcongr)
    have h5 := radius_pos x
    refine le_of_lt (α := NNReal) (h2 ⟨?_, (mapsTo_stripEnd ⟨hx.1, hT0.trans hx.2⟩).1⟩)
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨(abs_le_of_sq_le_sq ?_ h5.le).trans_lt h4, (abs_le_of_sq_le_sq ?_ h5.le).trans_lt h4⟩
    all_goals nlinarith [sq_add_sq_stripEnd x, sq_nonneg (stripEnd x).1, sq_nonneg (stripEnd x).2]
  refine (h.meas_ge_lt_top hp hp' hc.ne').not_ge ((measure_mono h3).trans' ?_)
  rw [area_image_stripEnd (measurableSet_Icc.prod measurableSet_Ici)
    (prod_mono le_rfl (Ici_subset_Ici.2 hT0)), Measure.volume_eq_prod, Measure.prod_prod]
  simp

variable [NormedSpace ℝ V]

/-- The value of a map and its derivatives in the directions of the orthonormal frame. -/
def frameJet (ρ : ℝ × ℝ → ℝ) (f : ℝ × ℝ → V) (x : ℝ × ℝ) : V × V × V :=
  (f x, (ρ x)⁻¹ • fderiv ℝ f x (1, 0), (ρ x)⁻¹ • fderiv ℝ f x (0, 1))

/-- A `C^1` map with compact support that vanishes at the punctures is at most a constant over the
conformal factor, with its derivatives. -/
theorem exists_factor_mul_norm_le {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h₀ : ∀ t ∈ P₀, f (0, t) = 0) (h₁ : ∀ t ∈ P₁, f (1, t) = 0) :
    ∃ C, ∀ x, factor P₀ P₁ x * ‖frameJet (factor P₀ P₁) f x‖ ≤ C := by
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₀, hM₀⟩ := ((hf.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((1, 0) : ℝ × ℝ)))).bounded_above_of_compact_support
      (hc.fderiv_apply ℝ (1, 0))
  obtain ⟨M₁, hM₁⟩ := ((hf.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := ((0, 1) : ℝ × ℝ)))).bounded_above_of_compact_support
      (hc.fderiv_apply ℝ (0, 1))
  have h2 : ∀ x, factor P₀ P₁ x * ‖f x‖ ≤ M + L := fun x => by
    set d := Metric.infDist (x.1 + x.2 * Complex.I) (punctures P₀ P₁) with hd
    have h3 : factor P₀ P₁ x ≤ 1 + (π * d)⁻¹ :=
      max_le (by linarith [inv_nonneg.2 (mul_nonneg Real.pi_pos.le
        (Metric.infDist_nonneg (x := (x.1 + x.2 * Complex.I : ℂ)) (s := punctures P₀ P₁)))])
        (le_add_of_nonneg_left zero_le_one)
    have h4 : (π * d)⁻¹ * ‖f x‖ ≤ L := by
      rcases (punctures P₀ P₁).eq_empty_or_nonempty with he | hne
      · simp [hd, he]
      obtain ⟨ζ, hζ, hdζ⟩ := finite_punctures.isClosed.exists_infDist_eq_dist hne
        (x.1 + x.2 * Complex.I)
      have h5 : f (ζ.re, ζ.im) = 0 := by
        rcases hζ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · simpa using h₀ t ht
        · simpa using h₁ t ht
      have h6 : ‖f x‖ ≤ L * d := by
        refine (dist_zero_right (f x) ▸ h5 ▸ hL.dist_le_mul x (ζ.re, ζ.im)).trans ?_
        rw [hd, hdζ, Prod.dist_eq]
        gcongr
        rw [Complex.dist_eq]
        refine max_le ?_ ?_
        · simpa [Real.dist_eq] using Complex.abs_re_le_norm (x.1 + x.2 * Complex.I - ζ)
        · simpa [Real.dist_eq] using Complex.abs_im_le_norm (x.1 + x.2 * Complex.I - ζ)
      have hd0 : 0 ≤ d := Metric.infDist_nonneg
      rcases hd0.eq_or_lt with h7 | h7
      · simp [← h7]
      · rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [Real.two_le_pi, mul_nonneg L.coe_nonneg hd0]
    nlinarith [hM x, norm_nonneg (f x)]
  refine ⟨M + L + M₀ + M₁, fun x => ?_⟩
  have h0 : 0 < factor P₀ P₁ x := one_pos.trans_le (one_le_factor x)
  have h3 := (norm_nonneg _).trans (hM₀ x)
  have h4 := (norm_nonneg _).trans (hM₁ x)
  rw [frameJet, Prod.norm_def, Prod.norm_def, norm_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg h0.le, mul_max_of_nonneg _ _ h0.le, mul_max_of_nonneg _ _ h0.le,
    mul_inv_cancel_left₀ h0.ne', mul_inv_cancel_left₀ h0.ne']
  have h5 := h2 x
  have h6 : 0 ≤ M + L := (mul_nonneg h0.le (norm_nonneg _)).trans h5
  exact max_le (by linarith) (max_le (by linarith [hM₀ x]) (by linarith [hM₁ x]))

theorem memLp_frameJet_factor {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h₀ : ∀ t ∈ P₀, f (0, t) = 0) (h₁ : ∀ t ∈ P₁, f (1, t) = 0) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hp' : p ≠ ⊤) : MemLp (frameJet (factor P₀ P₁) f) p (area P₀ P₁ (factor P₀ P₁)) := by
  obtain ⟨C, hC⟩ := exists_factor_mul_norm_le hf hc h₀ h₁
  have hm := measurable_factor (P₀ := P₀) (P₁ := P₁)
  have hF : StronglyMeasurable (frameJet (factor P₀ P₁) f) :=
    hf.continuous.stronglyMeasurable.prodMk
      ((hm.inv.stronglyMeasurable.smul ((hf.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).stronglyMeasurable).prodMk
        (hm.inv.stronglyMeasurable.smul ((hf.continuous_fderiv one_ne_zero).clm_apply
          continuous_const).stronglyMeasurable))
  have hp0 : p ≠ 0 := (two_pos.trans_le hp).ne'
  have hq : 2 ≤ p.toReal := (ENNReal.toReal_mono hp' hp).trans' (by simp)
  rw [← integrable_norm_rpow_iff hF.aestronglyMeasurable hp0 hp', area,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine Integrable.mono' (g := (tsupport f).indicator fun _ => C ^ p.toReal) ?_ ?_
    (ae_of_all _ fun x => ?_)
  · exact (integrable_indicator_iff (isClosed_tsupport f).measurableSet).2
      (integrableOn_const (hs := ((Measure.restrict_apply_le _ _).trans_lt
        hc.isCompact.measure_lt_top).ne))
  · exact ((by fun_prop : Measurable fun x => (ENNReal.ofReal (factor P₀ P₁ x ^ 2)).toReal).smul
      (hF.norm.measurable.pow_const _)).aestronglyMeasurable
  · have h0 := one_le_factor (P₀ := P₀) (P₁ := P₁) x
    have h1 : 0 ≤ factor P₀ P₁ x := zero_le_one.trans h0
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    by_cases hx : x ∈ tsupport f
    · rw [indicator_of_mem hx]
      calc factor P₀ P₁ x ^ 2 * ‖frameJet (factor P₀ P₁) f x‖ ^ p.toReal
          ≤ factor P₀ P₁ x ^ p.toReal * ‖frameJet (factor P₀ P₁) f x‖ ^ p.toReal := by
            gcongr
            exact_mod_cast Real.rpow_le_rpow_of_exponent_le h0 hq
        _ = (factor P₀ P₁ x * ‖frameJet (factor P₀ P₁) f x‖) ^ p.toReal :=
            (Real.mul_rpow h1 (norm_nonneg _)).symm
        _ ≤ C ^ p.toReal := Real.rpow_le_rpow (mul_nonneg h1 (norm_nonneg _)) (hC x) (by linarith)
    · rw [indicator_of_notMem hx, frameJet, image_eq_zero_of_notMem_tsupport hx,
        fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
      simp [(two_pos.trans_le hq).ne']

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A `C^1` map with compact support that vanishes at the punctures is of class `W^{1,p}` for each
metric with strip-like ends, `2 ≤ p < ∞`. -/
theorem memLp_frameJet (hρ : HasStripLikeEnds P₀ P₁ ρ) {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (h₀ : ∀ t ∈ P₀, f (0, t) = 0) (h₁ : ∀ t ∈ P₁, f (1, t) = 0)
    (hp : 2 ≤ p) (hp' : p ≠ ⊤) : MemLp (frameJet ρ f) p (area P₀ P₁ ρ) := by
  have hm := memLp_frameJet_factor hf hc h₀ h₁ hp hp'
  have h := isStripLike_factor P₀ P₁
  obtain ⟨K, hK⟩ := h.exists_le_mul hρ.isStripLike
  obtain ⟨L, hL⟩ := hρ.isStripLike.exists_le_mul h
  obtain ⟨e, he⟩ := exists_jetEquiv measurable_factor.aemeasurable hρ.aemeasurable h.2.1 hρ.pos V p
    hK hL
  refine (memLp_congr_ae (area_absolutelyContinuous.ae_le ?_)).1 (Lp.memLp (e (hm.toLp _)))
  filter_upwards [he (hm.toLp _), (restrict_absolutelyContinuous_area
    measurable_factor.aemeasurable h.2.1).ae_le hm.coeFn_toLp, ae_restrict_mem measurableSet_domain]
    with x k₁ k₂ hx
  rw [k₂] at k₁
  have h0 := (h.2.1 x hx).ne'
  refine Prod.ext k₁.1 (smul_right_injective _ (hρ.pos x hx).ne' (k₁.2.trans ?_))
  simp [frameJet, h0, (hρ.pos x hx).ne']

/-- An exponential weight with any exponents. -/
theorem exists_exponentialWeight (P₀ P₁ : Finset ℝ) (δ : ℂ → ℝ) (a b : ℝ) :
    ∃ σ : ExponentialWeight P₀ P₁,
      (∀ ζ ∈ punctures P₀ P₁, ∀ᶠ z : ℂ in 𝓝[≠] ζ,
        σ (z.re, z.im) = δ ζ * (-Real.log ‖z - ζ‖ / π)) ∧
      (∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, σ (s, t) = a * |t|) ∧
      ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, σ (s, t) = b * |t| := by
  have hg : ∀ ζ : ℂ, ContDiffOn ℝ ∞ (fun z => δ ζ * (-Real.log ‖z - ζ‖ / π)) {ζ}ᶜ := fun ζ => by
    have h : ∀ z ∈ ({ζ} : Set ℂ)ᶜ, z - ζ ≠ 0 := fun z hz => sub_ne_zero.2 hz
    exact contDiffOn_const.mul ((ContDiffOn.log ((contDiffOn_id.sub contDiffOn_const).norm ℝ h)
      fun z hz => norm_ne_zero_iff.2 (h z hz)).neg.div_const π)
  obtain ⟨L, hL, hL', hL0⟩ := exists_contDiffOn_compl_finite
    (finite_punctures (P₀ := P₀) (P₁ := P₁)) fun ζ _ => hg ζ
  obtain ⟨R, hR, hR'⟩ := (finite_punctures (P₀ := P₀) (P₁ := P₁)).isBounded.exists_pos_norm_lt
  let h (t : ℝ) : ℝ :=
    a * t * Real.smoothTransition (t - R) - b * t * Real.smoothTransition (-t - R)
  have hh : ContDiff ℝ ∞ h := ((contDiff_const.mul contDiff_id).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))).sub
      ((contDiff_const.mul contDiff_id).mul (Real.smoothTransition.contDiff.comp (by fun_prop)))
  let σ (x : ℝ × ℝ) : ℝ := L (Complex.equivRealProdCLM.symm x) + h x.2
  have h1 : ∀ ζ ∈ punctures P₀ P₁, ∀ᶠ z : ℂ in 𝓝[≠] ζ,
      σ (z.re, z.im) = δ ζ * (-Real.log ‖z - ζ‖ / π) := fun ζ hζ => by
    have h2 : |ζ.im| < R := (Complex.abs_im_le_norm ζ).trans_lt (hR' ζ hζ)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hL' ζ hζ),
      eventually_nhdsWithin_of_eventually_nhds
        (Complex.continuous_im.abs.continuousAt.eventually (gt_mem_nhds h2))] with z hz hz'
    have h3 := abs_lt.1 hz'
    have h4 : h z.im = 0 := by
      simp only [h]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
    simp only [σ, h4, add_zero]
    rw [show Complex.equivRealProdCLM.symm (z.re, z.im) = z from
      Complex.equivRealProdCLM.symm_apply_apply z, hz]
  obtain ⟨T, -, hT⟩ := (Metric.cobounded_eq_cocompact (α := ℂ) ▸
    hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 hL0
  have h2 : ∀ (s t : ℝ), T ≤ |t| → L (Complex.equivRealProdCLM.symm (s, t)) = 0 := fun s t ht =>
    hT (ht.trans (by simpa using Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm (s, t))))
  have h3 : ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1, σ (s, t) = a * |t| := by
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (R + 1)] with t ht ht' s _
    simp only [σ, h, h2 s t (ht.trans (le_abs_self t)), zero_add]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  have h4 : ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1, σ (s, t) = b * |t| := by
    filter_upwards [eventually_le_atBot (-T), eventually_le_atBot (-(R + 1))] with t ht ht' s _
    simp only [σ, h, h2 s t ((le_neg_of_le_neg ht).trans (neg_le_abs t)), zero_add]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), abs_of_nonpos (by linarith)]
    ring
  refine ⟨⟨σ, ?_, fun ζ hζ => ⟨δ ζ, fun z => -Complex.I * (z - ζ), by fun_prop, by simp, by simp,
    ?_⟩, ⟨a, h3⟩, ⟨b, h4⟩⟩, h1, h3, h4⟩
  · refine (hL.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn fun x hx h => ?_).add
      (hh.comp contDiff_snd).contDiffOn
    exact hx.2 (mem_punctures.1 (by rwa [Complex.equivRealProdCLM_symm_apply] at h))
  · have hζ' : ζ ∈ punctures P₀ P₁ := by
      rw [← mem_punctures] at hζ
      simpa using hζ
    filter_upwards [eventually_nhdsWithin_iff.1 (h1 ζ hζ')] with z hz
    refine ⟨fun h => by simp [h], fun hzd => ?_⟩
    rw [hz fun h : z = ζ => hzd.2 (h ▸ hζ)]
    simp

/-- At a puncture the weight `|z|^(-1/π)` has the exponent one. -/
theorem exists_exponentialWeight_log :
    ∃ σ : ExponentialWeight {0} ∅, ∀ᶠ z : ℂ in 𝓝[≠] 0, σ (z.re, z.im) = -Real.log ‖z‖ / π := by
  obtain ⟨σ, h, -⟩ := exists_exponentialWeight {0} ∅ (fun _ => 1) 0 0
  exact ⟨σ, (h 0 (by simp [punctures])).mono fun z hz => by simpa using hz⟩

/-- A weight that grows faster than exponentially is none. -/
theorem not_exponentialWeight_sq :
    ¬ ∃ σ : ExponentialWeight ∅ ∅, ∀ t : ℝ, 1 ≤ t → σ (0, t) = t ^ 2 := by
  rintro ⟨σ, h⟩
  obtain ⟨δ, hδ⟩ := σ.exists_top
  obtain ⟨t, h1, h2, h3⟩ := (hδ.and ((eventually_gt_atTop δ).and (eventually_ge_atTop 1))).exists
  have h4 := (h t h3).symm.trans (h1 0 (by simp))
  rw [abs_of_pos (by linarith)] at h4
  nlinarith

/-- A weight is smooth. -/
theorem not_exponentialWeight_abs : ¬ ∃ σ : ExponentialWeight ∅ ∅, ∀ x, σ x = |x.2| := by
  rintro ⟨σ, h⟩
  have h1 := ((σ.contDiffOn.differentiableOn (by simp)).comp (f := fun t : ℝ => ((1 / 2 : ℝ), t))
    (s := univ) (by fun_prop) fun t _ => ⟨⟨⟨by norm_num, by norm_num⟩, trivial⟩, by simp⟩)
      |>.differentiableAt (x := 0) univ_mem
  refine not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq (.of_forall fun t => ?_))
  simp [h]

/-- The weight `e^(δ τ)` on the strip, where the smooth function `τ` is the distance to the origin
far up and far down. -/
def stripWeight {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h : ∀ t, 1 ≤ |t| → τ t = |t|) (δ : ℝ) :
    ExponentialWeight ∅ ∅ where
  toFun x := δ * τ x.2
  contDiffOn := (contDiff_const.mul (hτ.comp contDiff_snd)).contDiffOn
  exists_coordinate ζ hζ := by simp at hζ
  exists_top := ⟨δ, (eventually_ge_atTop 1).mono fun t ht s _ => by
    rw [h t (ht.trans (le_abs_self t))]⟩
  exists_bot := ⟨δ, (eventually_le_atBot (-1)).mono fun t ht s _ => by
    rw [h t ((le_neg_of_le_neg ht).trans (neg_le_abs t))]⟩

/-- There is such a function `τ`. -/
theorem exists_contDiff_eq_abs : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ∀ t, 1 ≤ |t| → τ t = |t| := by
  refine ⟨fun t => t * (2 * Real.smoothTransition ((t + 1) / 2) - 1), contDiff_id.mul
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))).sub contDiff_const),
    fun t ht => ?_⟩
  dsimp only
  rcases le_abs.1 ht with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

variable [CompleteSpace V] {F₀ F₁ : ℝ → Submodule ℝ V} {hρ : HasStripLikeEnds P₀ P₁ ρ}
  {σ : ExponentialWeight P₀ P₁}

/-- **The sections do not depend on the metric**: for two metrics with strip-like ends the spaces
are isomorphic as topological vector spaces, by keeping the map. -/
theorem exists_sections_equiv (hρ' : HasStripLikeEnds P₀ P₁ ρ') :
    ∃ e : sections hρ σ F₀ F₁ p ≃L[ℝ] sections hρ' σ F₀ F₁ p,
      ∀ ξ, (fun x => ((e ξ).1 x).1) =ᵐ[volume.restrict (domain P₀ P₁)] fun x => (ξ.1 x).1 :=
  (exists_equiv_sections hρ hρ' σ F₀ F₁ p).imp fun _ he ξ => (he ξ).mono fun _ h => h.1

omit [Fact (1 ≤ p)] in
/-- Membership of a class given by a function, without weight. -/
theorem toLp_mem_sections {f : ℝ × ℝ → V × V × V} (hf : MemLp f p (area P₀ P₁ ρ)) :
    hf.toLp f ∈ sections hρ 0 F₀ F₁ p ↔
      HasWeakPartial (domain P₀ P₁) (1, 0) (fun x => (f x).1)
        (fun x => ρ x • (f x).2.1) ∧
      HasWeakPartial (domain P₀ P₁) (0, 1) (fun x => (f x).1)
        (fun x => ρ x • (f x).2.2) ∧
      ∃ u : ℝ × ℝ → V, ContinuousOn u (domain P₀ P₁) ∧
        (fun x => (f x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u ∧
        (∀ t ∉ P₀, u (0, t) ∈ F₀ t) ∧ ∀ t ∉ P₁, u (1, t) ∈ F₁ t := by
  have h := hρ.ae_restrict_of_area hf.coeFn_toLp
  have h1 : (fun x => (hf.toLp f x).1) =ᵐ[volume.restrict (domain P₀ P₁)] fun x => (f x).1 :=
    h.mono fun x hx => congrArg Prod.fst hx
  have h2 : (fun x => ρ x • (hf.toLp f x).2.1) =ᵐ[volume.restrict (domain P₀ P₁)]
      fun x => ρ x • (f x).2.1 := h.mono fun x hx => by simp only [hx]
  have h3 : (fun x => ρ x • (hf.toLp f x).2.2) =ᵐ[volume.restrict (domain P₀ P₁)]
      fun x => ρ x • (f x).2.2 := h.mono fun x hx => by simp only [hx]
  exact mem_sections_zero.trans ⟨fun ⟨k1, k2, u, hu, he, hb⟩ =>
      ⟨k1.congr h1 h2, k2.congr h1 h3, u, hu, h1.symm.trans he, hb⟩,
    fun ⟨k1, k2, u, hu, he, hb⟩ =>
      ⟨k1.congr h1.symm h2.symm, k2.congr h1.symm h3.symm, u, hu, h1.trans he, hb⟩⟩

/-- Without punctures and without weight the space is that of the sections on the strip. -/
theorem toLp_mem_sections_empty {f : ℝ × ℝ → V × V × V} (hf : MemLp f p (area ∅ ∅ fun _ => 1))
    (hf' : MemLp f p (volume.restrict strip)) :
    hf.toLp f ∈ sections hasStripLikeEnds_empty 0 F₀ F₁ p ↔
      hf'.toLp f ∈ stripBoundarySpace F₀ F₁ p := by
  have hd : domain ∅ ∅ = strip := by simp [domain]
  have h := hf'.coeFn_toLp
  have h1 : (fun x => (hf'.toLp f x).1) =ᵐ[volume.restrict strip] fun x => (f x).1 :=
    h.mono fun x hx => congrArg Prod.fst hx
  have h2 : (fun x => (hf'.toLp f x).2.1) =ᵐ[volume.restrict strip] fun x => (f x).2.1 :=
    h.mono fun x hx => by simp only [hx]
  have h3 : (fun x => (hf'.toLp f x).2.2) =ᵐ[volume.restrict strip] fun x => (f x).2.2 :=
    h.mono fun x hx => by simp only [hx]
  simp only [toLp_mem_sections, hd, one_smul, Finset.notMem_empty, not_false_eq_true,
    forall_const, ← forall_and]
  exact ⟨fun ⟨k1, k2, u, hu, he, hb⟩ =>
      ⟨⟨k1.congr h1.symm h2.symm, k2.congr h1.symm h3.symm⟩, u, hu, h1.trans he, hb⟩,
    fun ⟨⟨k1, k2⟩, u, hu, he, hb⟩ => ⟨k1.congr h1 h2, k2.congr h1 h3, u, hu, h1.symm.trans he, hb⟩⟩

/-- A `C^1` map with compact support that vanishes at the punctures and satisfies the boundary
conditions is a section of class `W^{1,p}`, for `2 ≤ p < ∞`. -/
theorem exists_mem_sections {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h₀ : ∀ t ∈ P₀, f (0, t) = 0) (h₁ : ∀ t ∈ P₁, f (1, t) = 0) (hF₀ : ∀ t, f (0, t) ∈ F₀ t)
    (hF₁ : ∀ t, f (1, t) ∈ F₁ t) (hp : 2 ≤ p) (hp' : p ≠ ⊤) :
    ∃ ξ ∈ sections hρ 0 F₀ F₁ p,
      (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] f := by
  have hm := memLp_frameJet hρ hf hc h₀ h₁ hp hp'
  refine ⟨hm.toLp _, (toLp_mem_sections hm).2 ⟨?_, ?_, f, hf.continuous.continuousOn, .rfl,
    fun t _ => hF₀ t, fun t _ => hF₁ t⟩,
    (hρ.ae_restrict_of_area hm.coeFn_toLp).mono fun x hx => congrArg Prod.fst hx⟩
  all_goals
    exact (SobolevStripSanity.hasWeakPartial_fderiv hf _ _).congr .rfl
      ((ae_restrict_mem measurableSet_domain).mono fun x hx =>
        (smul_inv_smul₀ (hρ.pos x hx).ne' _).symm)

omit [Fact (1 ≤ p)] in
/-- A function continuous on the punctured strip that agrees with a section almost everywhere
satisfies the boundary conditions. -/
theorem boundary_values_of_mem {ξ : Lp (V × V × V) p (area P₀ P₁ ρ)}
    (hξ : ξ ∈ sections hρ σ F₀ F₁ p) {f : ℝ × ℝ → V} (hf : ContinuousOn f (domain P₀ P₁))
    (h : (fun x => (ξ x).1) =ᵐ[volume.restrict (domain P₀ P₁)] fun x => Real.exp (σ x) • f x) :
    (∀ t ∉ P₀, f (0, t) ∈ F₀ t) ∧ ∀ t ∉ P₁, f (1, t) ∈ F₁ t := by
  obtain ⟨u, u₀, u₁, hu, -, -, he, h₀, h₁⟩ := hξ
  have h1 : Ioo 0 1 ×ˢ univ ⊆ interior (domain P₀ P₁) := by
    refine interior_maximal (fun x hx => ⟨⟨⟨hx.1.1.le, hx.1.2.le⟩, trivial⟩, ?_⟩)
      (isOpen_Ioo.prod isOpen_univ)
    rintro (h | h)
    · exact hx.1.1.ne' h.1
    · exact hx.1.2.ne h.1
  have h2 : domain P₀ P₁ ⊆ closure (interior (domain P₀ P₁)) := by
    refine sdiff_subset.trans (subset_trans ?_ (closure_mono h1))
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  have h3 : f =ᵐ[volume.restrict (domain P₀ P₁)] u := by
    filter_upwards [h, he] with x k₁ k₂
    exact smul_right_injective V (Real.exp_ne_zero (σ x)) (k₁.symm.trans (congrArg Prod.fst k₂))
  have h4 := Measure.eqOn_of_ae_eq h3 hf hu h2
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [h4 (by simp [domain, ht])]
    exact h₀ t ht
  · rw [h4 (by simp [domain, ht])]
    exact h₁ t ht

omit [Fact (1 ≤ p)] in
/-- **The weight.** A `C^1` map whose product with the weight, together with its derivatives, is of
class `L^p` is a section if and only if it satisfies the boundary conditions. -/
theorem toLp_mem_sections_weight {f : ℝ × ℝ → V} (hf : ContDiff ℝ 1 f)
    (hm : MemLp (fun x => Real.exp (σ x) • frameJet ρ f x) p (area P₀ P₁ ρ)) :
    hm.toLp _ ∈ sections hρ σ F₀ F₁ p ↔
      (∀ t ∉ P₀, f (0, t) ∈ F₀ t) ∧ ∀ t ∉ P₁, f (1, t) ∈ F₁ t := by
  have h := hρ.ae_restrict_of_area hm.coeFn_toLp
  refine ⟨fun h' => boundary_values_of_mem h' hf.continuous.continuousOn
    (h.mono fun x hx => congrArg Prod.fst hx), fun hb => ⟨f, _, _, hf.continuous.continuousOn, ?_,
    ?_, h, hb⟩⟩
  all_goals exact SobolevStripSanity.hasWeakPartial_fderiv hf _ _

section Constants

variable {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 1 ≤ |t| → τ t = |t|)

include hτ hτ' in
omit [Fact (1 ≤ p)] in
theorem memLp_exp_mul {δ : ℝ} (hδ : δ < 0) (hp : p ≠ 0) (hp' : p ≠ ⊤) :
    MemLp (fun x : ℝ × ℝ => Real.exp (δ * τ x.2)) p (volume.restrict strip) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hc : Continuous fun t => Real.exp (p.toReal * δ * τ t) := by
    have := hτ.continuous
    fun_prop
  have h1 : Integrable fun t => Real.exp (p.toReal * δ * τ t) := by
    refine hc.locallyIntegrable.integrable_of_isBigO_atBot_atTop
      (g := fun t => Real.exp (-(p.toReal * δ) * t)) (g' := fun t => Real.exp (p.toReal * δ * t))
      (Filter.EventuallyEq.isBigO ?_) ?_ (Filter.EventuallyEq.isBigO ?_) ?_
    · filter_upwards [eventually_le_atBot (-1)] with t ht
      rw [hτ' t ((le_neg_of_le_neg ht).trans (neg_le_abs t)), abs_of_nonpos (by linarith)]
      ring_nf
    · exact ⟨_, Iic_mem_atBot 0, integrableOn_exp_mul_Iic (by nlinarith) 0⟩
    · filter_upwards [eventually_ge_atTop 1] with t ht
      rw [hτ' t (ht.trans (le_abs_self t)), abs_of_nonneg (by linarith)]
    · exact ⟨_, Ioi_mem_atTop 0, integrableOn_exp_mul_Ioi (by nlinarith) 0⟩
  have h2 : Continuous fun x : ℝ × ℝ => Real.exp (δ * τ x.2) := by
    have := hτ.continuous
    fun_prop
  refine (integrable_norm_rpow_iff h2.aestronglyMeasurable hp hp').1 ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  refine ((integrable_const (1 : ℝ)).mul_prod h1).congr (.of_forall fun x => ?_)
  dsimp only
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

/-- **Constant maps.** On the strip with a negative weight the constant maps that satisfy the
boundary conditions are sections. -/
theorem exists_mem_const {δ : ℝ} (hδ : δ < 0) (hp' : p ≠ ⊤) {v : V} (h₀ : ∀ t, v ∈ F₀ t)
    (h₁ : ∀ t, v ∈ F₁ t) : ∃ ξ ∈ sections hasStripLikeEnds_empty (stripWeight hτ hτ' δ) F₀ F₁ p,
      ξ =ᵐ[volume.restrict strip] fun x => Real.exp (δ * τ x.2) • (v, 0, 0) := by
  have h2 : ∀ x, frameJet (fun _ => 1) (fun _ => v) x = (v, 0, 0) := fun x => by simp [frameJet]
  have hm : MemLp (fun x => Real.exp (stripWeight hτ hτ' δ x) •
      frameJet (fun _ => 1) (fun _ => v) x) p (area ∅ ∅ fun _ => 1) := by
    simp only [h2, area_empty]
    exact (ContinuousLinearMap.toSpanSingleton ℝ (v, (0 : V), (0 : V))).comp_memLp'
      (memLp_exp_mul hτ hτ' hδ (zero_lt_one.trans_le Fact.out).ne' hp')
  refine ⟨_, (toLp_mem_sections_weight contDiff_const hm).2 ⟨fun t _ => h₀ t, fun t _ => h₁ t⟩, ?_⟩
  have h3 := hasStripLikeEnds_empty.ae_restrict_of_area hm.coeFn_toLp
  rw [show domain ∅ ∅ = strip by simp [domain]] at h3
  simp only [h2] at h3 ⊢
  exact h3

/-- The constant map `1` is a section for the weight that is `e^(-|t|)` far up and far down. -/
theorem exists_mem_one :
    ∃ (hρ : HasStripLikeEnds ∅ ∅ fun _ => 1) (σ : ExponentialWeight ∅ ∅),
      (∀ x : ℝ × ℝ, 1 ≤ |x.2| → σ x = -|x.2|) ∧
      ∃ ξ ∈ sections hρ σ (fun _ => (⊤ : Submodule ℝ ℝ)) (fun _ => ⊤) 1,
        ξ =ᵐ[volume.restrict (domain ∅ ∅)] fun x => Real.exp (σ x) • (1, 0, 0) := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_contDiff_eq_abs
  obtain ⟨ξ, hξ, h⟩ := exists_mem_const (F₀ := fun _ => (⊤ : Submodule ℝ ℝ)) (F₁ := fun _ => ⊤)
    (p := 1) hτ hτ' neg_one_lt_zero (by simp) (v := 1) (fun _ => trivial) fun _ => trivial
  refine ⟨hasStripLikeEnds_empty, stripWeight hτ hτ' (-1), fun x hx => ?_, ξ, hξ, ?_⟩
  · exact (congrArg (-1 * ·) (hτ' x.2 hx)).trans (neg_one_mul _)
  · rw [show domain ∅ ∅ = strip by simp [domain]]
    exact h

/-- Without a weight no constant map but zero is a section. -/
theorem not_mem_const (hp' : p ≠ ⊤) {v : V} (hv : v ≠ 0) :
    ¬ ∃ ξ ∈ sections hasStripLikeEnds_empty 0 F₀ F₁ p,
      (fun x => (ξ x).1) =ᵐ[volume.restrict strip] fun _ => v := by
  rintro ⟨ξ, -, h⟩
  have h1 : MemLp (fun x => (ξ x).1) p (volume.restrict strip) := area_empty ▸ (Lp.memLp ξ).fst
  have h2 := (memLp_const_iff (zero_lt_one.trans_le Fact.out).ne' hp').1 ((memLp_congr_ae h).1 h1)
  simp [hv, Measure.volume_eq_prod, Measure.prod_prod] at h2

end Constants

/-- The point `(0, 0)` is removed for the puncture `0` on the edge `s = 0`, the point `(1, 0)` is
not. -/
theorem mem_domain : (0, 0) ∉ domain {0} ∅ ∧ (1, 0) ∈ domain {0} ∅ := by
  simp [domain]

/-- The bump at the edge `s = 1`, times `i`, is a section for real values on the edge `s = 0` and
imaginary ones on the edge `s = 1`. -/
theorem exists_mem_bump_one :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ (ρ : ℝ × ℝ → ℝ) (hρ : HasStripLikeEnds {0} ∅ ρ),
      ∃ ξ ∈ sections hρ 0 (fun _ => Submodule.span ℝ {1}) (fun _ => Submodule.span ℝ {Complex.I}) 3,
        (fun x => (ξ x).1) =ᵐ[volume.restrict (domain {0} ∅)] fun x => bump 1 x • Complex.I := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h := contDiff_bump_smul 1 (contDiff_const (c := Complex.I))
  have h0 : ∀ t : ℝ, bump 1 (0, t) • Complex.I = 0 := fun t => by
    rw [bump_eq_zero (by norm_num), zero_smul]
  exact ⟨_, hasStripLikeEnds_origin ⟨1, 2, one_pos, one_lt_two⟩, exists_mem_sections h.1 h.2
    (fun t _ => h0 t)
    (fun t ht => by simp at ht) (fun t => (h0 t).symm ▸ zero_mem _)
    (fun t => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) (by norm_num)
    (by norm_num)⟩

/-- The bump itself is none. -/
theorem not_mem_bump_one :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ (ρ : ℝ × ℝ → ℝ) (hρ : HasStripLikeEnds {0} ∅ ρ),
      ∃ ξ ∈ sections hρ 0 (fun _ => Submodule.span ℝ {1}) (fun _ => Submodule.span ℝ {Complex.I}) 3,
        (fun x => (ξ x).1) =ᵐ[volume.restrict (domain {0} ∅)] fun x => bump 1 x • 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  rintro ⟨ρ, hρ, ξ, hξ, h⟩
  have h1 : bump 1 (1, 0) • (1 : ℂ) ∈ Submodule.span ℝ {Complex.I} := (boundary_values_of_mem hξ
    ((bump 1).continuous.smul continuous_const).continuousOn
      (h.trans (.of_forall fun x => by simp))).2 0 (by simp)
  rw [bump_center, one_smul, Submodule.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  simpa using congrArg Complex.re hc

/-- The bump at the puncture is no section, as it does not vanish there. -/
theorem not_mem_bump_zero :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ¬ ∃ (ρ : ℝ × ℝ → ℝ) (hρ : HasStripLikeEnds {0} ∅ ρ),
      ∃ ξ ∈ sections hρ 0 (fun _ => (⊤ : Submodule ℝ ℝ)) (fun _ => ⊤) 3,
        (fun x => (ξ x).1) =ᵐ[volume.restrict (domain {0} ∅)] bump 0 := by
  rintro ⟨ρ, hρ, ξ, -, h⟩
  have h1 : MemLp (bump 0) 3 (area {0} ∅ ρ) :=
    ((memLp_congr_ae ((withDensity_absolutelyContinuous _ _).ae_eq h)).1 (Lp.memLp ξ).fst)
  refine one_ne_zero ((bump_center 0).symm.trans
    (eq_zero_of_memLp hρ (by norm_num) (by norm_num) h1 (bump 0).continuous.continuousWithinAt))

/-- The coordinate `s`, cut off, vanishes at the puncture and is a section. -/
theorem exists_mem_coordinate (hρ : HasStripLikeEnds {0} ∅ ρ) :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∃ ξ ∈ sections hρ 0 (fun _ => (⊤ : Submodule ℝ ℝ)) (fun _ => ⊤) 3,
      (fun x => (ξ x).1) =ᵐ[volume.restrict (domain {0} ∅)] fun x => bump 0 x * x.1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h := contDiff_bump_smul 0 (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact exists_mem_sections h.1 h.2 (fun t _ => by simp) (fun t ht => by simp at ht)
    (fun _ => trivial) (fun _ => trivial) (by norm_num) (by norm_num)

end Published2.PuncturedStrip.Sanity

end
