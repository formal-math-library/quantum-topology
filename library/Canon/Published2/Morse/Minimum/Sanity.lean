import Canon.Published2.Morse.Minimum
import Canon.Manifold.Morse.Sanity

/-!
# Tests for nondegenerate minima

Examples: `t²`, `x² + y²` and every positive definite diagonal form at the origin. Non-examples:
the maximum of `-t²`, the saddle of `x² - y²`, and the degenerate minimum of `t⁴`. On the line a
nondegenerate minimum is a point with `f' = 0` and `f'' > 0`. In general the Hessian is positive
definite, and the nondegenerate minima are the local minima among the nondegenerate critical points.
-/

namespace Published2.Morse.MinimumSanity

open Filter Topology Set Manifold
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

/-! ### Values -/

/-- On the line: `f' = 0` and `f'' > 0`. -/
theorem isNondegenerateMinimum_real_iff {f : ℝ → ℝ} {x : ℝ} :
    IsNondegenerateMinimum 𝓘(ℝ, ℝ) f x ↔
      DifferentiableAt ℝ f x ∧ deriv f x = 0 ∧ 0 < deriv (deriv f) x := by
  have hH : ∀ u : ℝ, chartHessianB 𝓘(ℝ, ℝ) f x u u = u * u * deriv (deriv f) x := fun u => by
    rw [chartHessian_eq_fderiv_fderiv, SecondDerivative.fderiv_fderiv_real]
  rw [IsNondegenerateMinimum, MorseSanity.isNondegenerateCriticalPoint_real_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, lt_of_le_of_ne (not_lt.1 fun hneg => ?_) h3.symm⟩
    rw [morseIndex_eq_finrank_of_neg BoundarylessManifold.isInteriorPoint fun u hu => by
      rw [hH]; exact mul_neg_of_pos_of_neg (mul_self_pos.2 hu) hneg] at h4
    simp at h4
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨h1, h2⟩, h3.ne'⟩, morseIndex_eq_zero_of_nonneg fun u => by
      rw [hH]; exact mul_nonneg (mul_self_nonneg u) h3.le⟩

/-- The origin is a nondegenerate minimum of `t²`. -/
theorem isNondegenerateMinimum_sq : IsNondegenerateMinimum 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 0 := by
  rw [isNondegenerateMinimum_real_iff]
  have h1 : deriv (fun t : ℝ => t ^ 2) = fun t => 2 * t := by funext t; simp
  refine ⟨by fun_prop, by simp, ?_⟩
  rw [h1]
  simp

/-- The maximum of `-t²` is no minimum, although it is nondegenerate. -/
theorem not_isNondegenerateMinimum_neg_sq :
    ¬ IsNondegenerateMinimum 𝓘(ℝ, ℝ) (fun t : ℝ => -t ^ 2) 0 := fun h => by
  have := MorseSanity.morseIndex_neg_sq.2.2
  rw [h.2] at this
  exact zero_ne_one this

/-- The minimum of `t⁴` is degenerate. -/
theorem not_isNondegenerateMinimum_pow_four :
    ¬ IsNondegenerateMinimum 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 4) 0 := by
  rw [isNondegenerateMinimum_real_iff]
  have h1 : deriv (fun t : ℝ => t ^ 4) = fun t => 4 * t ^ 3 := by funext t; simp
  have h2 : deriv (fun t : ℝ => 4 * t ^ 3) 0 = 0 := by simp
  rw [h1, h2]
  simp

/-- The point `1` is not critical for `t²`. -/
theorem not_isNondegenerateMinimum_sq_one :
    ¬ IsNondegenerateMinimum 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) 1 := fun h =>
  MorseSanity.not_isNondegenerateCriticalPoint_sq_one h.1

/-- The origin is a nondegenerate minimum of `x² + y²`. -/
theorem isNondegenerateMinimum_sq_add_sq :
    IsNondegenerateMinimum 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) 0 :=
  ⟨MorseSanity.isNondegenerateCriticalPoint_sq_add_sq, MorseSanity.morseIndex_sq_add_sq⟩

/-- The saddle of `x² - y²` is no minimum. -/
theorem not_isNondegenerateMinimum_sq_sub_sq :
    ¬ IsNondegenerateMinimum 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p.1 ^ 2 - p.2 ^ 2) 0 := fun h => by
  have := MorseSanity.morseIndex_sq_sub_sq
  rw [h.2] at this
  exact zero_ne_one this

/-- The function `c + ε₁ x₁² + … + εₙ xₙ²` with nonzero coefficients has a nondegenerate minimum
at the origin if and only if all coefficients are positive. -/
theorem isNondegenerateMinimum_sum_mul_sq_iff {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ i, ε i ≠ 0)
    (c : ℝ) :
    IsNondegenerateMinimum 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) => c + ∑ i, ε i * x i ^ 2) 0 ↔ ∀ i, 0 < ε i := by
  obtain ⟨h1, h2⟩ := MorseSanity.morseIndex_sum_mul_sq ε hε c
  rw [IsNondegenerateMinimum, h2, Set.ncard_eq_zero]
  refine ⟨fun h i => ?_, fun h => ⟨h1, ?_⟩⟩
  · exact lt_of_le_of_ne (not_lt.1 fun hi => (h.2.subset hi : i ∈ (∅ : Set (Fin n)))) (hε i).symm
  · exact Set.eq_empty_of_forall_notMem fun i hi => lt_asymm hi (h i)

/-! ### Properties -/

/-- At an interior critical point of a function of class `C²`: a nondegenerate minimum is a point
at which the Hessian is positive definite. -/
theorem isNondegenerateMinimum_iff_forall_pos {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    IsNondegenerateMinimum I f x ↔
      IsCriticalPoint I f x ∧ ∀ v : E, v ≠ 0 → 0 < chartHessianB I f x v v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.2.1, ?_⟩
    -- no value is negative, as a vector with a negative value spans a line
    have hnn : ∀ v : E, 0 ≤ chartHessianB I f x v v := by
      intro v
      by_contra hv
      have hv0 : v ≠ 0 := by rintro rfl; simp at hv
      have := (MorseSanity.isGreatest_morseIndex I f hx).2
        ⟨Submodule.span ℝ {v}, finrank_span_singleton hv0, fun w hw hw0 => by
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
          have ha : a ≠ 0 := by rintro rfl; simp at hw0
          simp only [map_smul, smul_apply, smul_eq_mul]
          rw [← mul_assoc]
          exact mul_neg_of_pos_of_neg (mul_self_pos.2 ha) (not_le.1 hv)⟩
      rw [h2] at this
      exact absurd this (by norm_num)
    intro v hv
    refine lt_of_le_of_ne (hnn v) fun h0 => ?_
    obtain ⟨u, hu⟩ := h1.2.2 v hv
    -- the quadratic polynomial `t ↦ B (u + t v) (u + t v)` is linear and non-negative
    have key : ∀ t : ℝ, 0 ≤ chartHessianB I f x u u + 2 * t * chartHessianB I f x v u := by
      intro t
      have := hnn (u + t • v)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at this
      rw [chartHessian_comm hx hf u v, ← h0] at this
      linarith
    have h3 := key (-(chartHessianB I f x u u + 1) / (2 * chartHessianB I f x v u))
    have h4 : 2 * (-(chartHessianB I f x u u + 1) / (2 * chartHessianB I f x v u)) *
        chartHessianB I f x v u = -(chartHessianB I f x u u + 1) := by
      field_simp
    rw [h4] at h3
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨hx, h1, fun u hu => ⟨u, (h2 u hu).ne'⟩⟩, morseIndex_eq_zero_of_nonneg fun u => ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (h2 u hu).le

/-- A function of class `C²` on a vector space with vanishing derivative and positive definite
second derivative at a point has a strict local minimum there. -/
theorem eventually_lt_of_forall_pos {g : E → ℝ} {p : E} (hg : ContDiffAt ℝ 2 g p)
    (h0 : fderiv ℝ g p = 0) (hpos : ∀ v : E, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ g) p v v) :
    ∀ᶠ y in 𝓝 p, y ≠ p → g p < g y := by
  have hC : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hH : ContinuousAt (fderiv ℝ (fderiv ℝ g)) p :=
    ((hg.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hP : ∀ᶠ y in 𝓝 p, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < fderiv ℝ (fderiv ℝ g) y v v := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : ContinuousAt (fun z : E × E => fderiv ℝ (fderiv ℝ g) z.1 z.2 z.2) (p, v) :=
      ((hH.comp continuousAt_fst).clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact hc.eventually (lt_mem_nhds (hpos v (by rintro rfl; simp at hv)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and hP)
  filter_upwards [Metric.ball_mem_nhds p hr] with y hy hyp
  have hv : y - p ≠ 0 := sub_ne_zero.2 hyp
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t • (y - p) ∈ Metric.ball p r := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • (y - p)) (y - p) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (y - p)).const_add p
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (p + t • (y - p)))
      (fderiv ℝ g (p + t • (y - p)) (y - p)) t := fun t ht =>
    ((hball _ (hmem t ht)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ g (p + t • (y - p)) (y - p))
      (fderiv ℝ (fderiv ℝ g) (p + t • (y - p)) (y - p) (y - p)) t := fun t ht => by
    have h1 := (((hball _ (hmem t ht)).1.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
    exact h1.clm_apply (hasDerivAt_const t (y - p)) |>.congr_deriv (by simp)
  have hpos2 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < fderiv ℝ (fderiv ℝ g) (p + t • (y - p)) (y - p) (y - p) := fun t ht => by
    have h1 := (hball _ (hmem t ht)).2 (‖y - p‖⁻¹ • (y - p)) (by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])
    simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  have hmono : StrictMonoOn (fun t : ℝ => fderiv ℝ g (p + t • (y - p)) (y - p)) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hd2 t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hd2 t (interior_subset ht)).deriv]; exact hpos2 t (interior_subset ht)
  have hmono' : StrictMonoOn (fun t : ℝ => g (p + t • (y - p))) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        rw [(hd1 t (Ioo_subset_Icc_self ht)).deriv]
        have := hmono (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ht) ht.1
        simpa [h0] using this
  simpa using hmono' (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

omit [FiniteDimensional ℝ E] [IsManifold I 2 M] in
/-- In the chart at an interior point a function of class `C²` is of class `C²` too, and its Hessian
is the second derivative. -/
theorem contDiffAt_chart {f : M → ℝ} {x : M} (hx : I.IsInteriorPoint x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    ContDiffAt ℝ 2 (f ∘ (extChartAt I x).symm) (extChartAt I x x) ∧
      chartHessianB I f x =
        fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I x).symm)) (extChartAt I x x) := by
  have hU : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 hx
  constructor
  · have h1 := (contMDiffAt_iff.1 hf).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1
    exact h1.contDiffAt hU
  · rw [chartHessianB, fderivWithin_of_mem_nhds hU]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy
    exact fderivWithin_of_mem_nhds hy

/-- A nondegenerate minimum of a function of class `C²` is a strict local minimum. -/
theorem eventually_lt {f : M → ℝ} {x : M} (h : IsNondegenerateMinimum I f x)
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) : ∀ᶠ y in 𝓝 x, y ≠ x → f x < f y := by
  have hx : I.IsInteriorPoint x := h.1.1
  obtain ⟨hg, hH⟩ := contDiffAt_chart hx hf
  obtain ⟨h1, h2⟩ := (isNondegenerateMinimum_iff_forall_pos hx hf).1 h
  have h0 := (isCriticalPoint_iff_fderivWithin.1 h1).2.2
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)] at h0
  have := eventually_lt_of_forall_pos hg h0 fun v hv => by rw [← hH]; exact h2 v hv
  filter_upwards [(continuousAt_extChartAt (I := I) x).eventually this,
    extChartAt_source_mem_nhds (I := I) x] with y hy hys hyx
  have := hy fun h3 => hyx ((extChartAt I x).injOn hys (mem_extChartAt_source x) h3)
  rwa [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hys,
    extChartAt_to_inv] at this

omit [FiniteDimensional ℝ E] in
/-- A function of class `C²` on a vector space with vanishing derivative at a local minimum has a
second derivative there that is nowhere negative. -/
theorem fderiv_fderiv_nonneg {g : E → ℝ} {p : E} (hg : ContDiffAt ℝ 2 g p)
    (h0 : fderiv ℝ g p = 0) (hp : IsLocalMin g p) (v : E) : 0 ≤ fderiv ℝ (fderiv ℝ g) p v v := by
  by_contra hv
  -- on the line through `p` in the direction `v` the function `-g` has a strict minimum
  have hl0 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hl : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have h : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa only [hl0] using h.tendsto 0
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hd1 : deriv (fun t : ℝ => -g (p + t • v)) =ᶠ[𝓝 0] fun t => -fderiv ℝ g (p + t • v) v := by
    filter_upwards [hl.eventually (hg.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).neg.deriv
  have hd2 : deriv (deriv fun t : ℝ => -g (p + t • v)) 0 = -fderiv ℝ (fderiv ℝ g) p v v := by
    have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) (p + (0 : ℝ) • v) := by
      rw [hl0]
      exact ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ g (p + t • v)) (fderiv ℝ (fderiv ℝ g) p v) 0 :=
      h1.comp_hasDerivAt (0 : ℝ) (hline 0)
    have h3 := (h2.clm_apply (hasDerivAt_const (0 : ℝ) v)).neg.deriv
    rw [map_zero, add_zero] at h3
    exact hd1.deriv_eq.trans h3
  have hC : ContDiffAt ℝ 2 (fun t : ℝ => -g (p + t • v)) 0 := by
    have h1 : ContDiffAt ℝ 2 g (p + (0 : ℝ) • v) := by rwa [hl0]
    exact (h1.comp (0 : ℝ) (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => p + t • v) 0)).neg
  have h3 := eventually_lt_of_forall_pos hC
    (by
      ext
      rw [fderiv_apply_one_eq_deriv, hd1.eq_of_nhds, hl0, h0]
      simp)
    fun t ht => by
      rw [SecondDerivative.fderiv_fderiv_real, hd2]
      exact mul_pos (mul_self_pos.2 ht) (by linarith)
  obtain ⟨t, ⟨h4, h5⟩, ht⟩ := (((h3.and (hl.eventually hp)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {(0 : ℝ)}ᶜ ∈ 𝓝[≠] 0)).exists
  have := h4 ht
  rw [hl0] at this
  linarith

/-- A nondegenerate critical point of a function of class `C²` is a local minimum exactly if its
index is zero. -/
theorem isNondegenerateMinimum_iff_isLocalMin {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    IsNondegenerateMinimum I f x ↔ IsNondegenerateCriticalPointB I f x ∧ IsLocalMin f x := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, morseIndex_eq_zero_of_nonneg fun v => ?_⟩⟩
  · filter_upwards [eventually_lt h hf] with y hy
    rcases eq_or_ne y x with rfl | hyx
    · exact le_rfl
    · exact (hy hyx).le
  · obtain ⟨hg, hH⟩ := contDiffAt_chart h1.1 hf
    have hU : range I ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1 h1.1
    have h0 := (isCriticalPoint_iff_fderivWithin.1 h1.2.1).2.2
    rw [fderivWithin_of_mem_nhds hU] at h0
    rw [hH]
    refine fderiv_fderiv_nonneg hg h0 ?_ v
    have h3 : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
      simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
    filter_upwards [h3.eventually h2] with y hy
    rwa [Function.comp_apply, Function.comp_apply, extChartAt_to_inv]

end Published2.Morse.MinimumSanity
