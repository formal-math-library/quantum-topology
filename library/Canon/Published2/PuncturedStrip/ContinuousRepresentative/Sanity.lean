import Canon.Published2.PuncturedStrip.ContinuousRepresentative
import Canon.Published2.PuncturedStrip.Sanity

/-!
# Tests for the continuity of Sobolev sections on a strip with boundary punctures

* `apply_eq`: the value of a section that is given by a continuous map.
* `mem_boundary`: the boundary conditions.
* `injective`: a section is determined by its values.
* `tendsto_puncture`: sections tend to zero at the punctures.
* `bump`: a bump around an inner point is its own continuous representative. -/

noncomputable section

namespace Published2.PuncturedStrip.ContinuousRepresentativeSanity

open FloerAnalysis MeasureTheory Set Filter Topology Morrey
open scoped BoundedContinuousFunction ENNReal Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {P₀ P₁ : Finset ℝ}
  {ρ : ℝ × ℝ → ℝ} {hρ : HasStripLikeEnds P₀ P₁ ρ} {F₀ F₁ : ℝ → Submodule ℝ V} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- The continuous representative agrees with the section almost everywhere. -/
theorem ae_eq (hp : 2 < p) (ξ : sections hρ 0 F₀ F₁ p) :
    ∀ᵐ x, ∀ hx : x ∈ domain P₀ P₁, continuousRepresentative hp ξ ⟨x, hx⟩ = (ξ.1 x).1 :=
  (exists_representative hp ξ).choose_spec

/-- If a map that is continuous on the strip without the punctures agrees with a section almost
everywhere, it is its continuous representative. -/
theorem apply_eq (hp : 2 < p) (ξ : sections hρ 0 F₀ F₁ p) {u : ℝ × ℝ → V}
    (hu : ContinuousOn u (domain P₀ P₁))
    (h : (fun x => (ξ.1 x).1) =ᵐ[volume.restrict (domain P₀ P₁)] u) (x : domain P₀ P₁) :
    continuousRepresentative hp ξ x = u x := by
  refine congrFun (eq_of_ae_eq (map_continuous (continuousRepresentative hp ξ)) hu.domRestrict ?_) x
  filter_upwards [ae_eq hp ξ, (ae_restrict_iff' measurableSet_domain).1 h] with x h₁ h₂ hx
  exact (h₁ hx).trans (h₂ hx)

/-- The representative satisfies the boundary conditions. -/
theorem mem_boundary (hp : 2 < p) (ξ : sections hρ 0 F₀ F₁ p) {t : ℝ} :
    (∀ h : t ∉ P₀, continuousRepresentative hp ξ ⟨(0, t), by simp [domain, h]⟩ ∈ F₀ t) ∧
      ∀ h : t ∉ P₁, continuousRepresentative hp ξ ⟨(1, t), by simp [domain, h]⟩ ∈ F₁ t := by
  obtain ⟨-, -, u, hu, he, h₀, h₁⟩ := mem_sections_zero.1 ξ.2
  exact ⟨fun h => apply_eq hp ξ hu he _ ▸ h₀ t h, fun h => apply_eq hp ξ hu he _ ▸ h₁ t h⟩

/-- The weak derivative of the zero map is zero almost everywhere. -/
theorem ae_eq_zero_of_hasWeakPartial {U : Set (ℝ × ℝ)} {v : ℝ × ℝ} {g : ℝ × ℝ → V}
    (h : HasWeakPartial U v 0 g) : ∀ᵐ x, x ∈ interior U → g x = 0 := by
  refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero (fun x hx => ?_)
    fun w hw hc hs => ?_
  · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx)
    let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨Metric.closedBall x (r / 2), mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds x (half_pos hr)), ?_⟩
    refine (((h φ φ.contDiff φ.hasCompactSupport (φ.tsupport_eq ▸ hrU)).1.mono_set
      ((Metric.closedBall_subset_closedBall (half_le_self hr.le)).trans
        (hrU.trans interior_subset))).congr_fun (fun y hy => ?_) measurableSet_closedBall)
    dsimp only
    rw [φ.one_of_mem_closedBall hy, one_smul]
  · have h1 := (h w hw hc hs).2.2
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (interior_subset (hs h)), zero_smul],
      show (fun x => fderiv ℝ w x v • (0 : ℝ × ℝ → V) x) = 0 from funext fun x => smul_zero _,
      integral_zero', neg_zero] at h1

/-- A section is determined by its values: the map is an embedding. -/
theorem injective (hp : 2 < p) :
    Function.Injective (continuousRepresentative hp : sections hρ 0 F₀ F₁ p →L[ℝ] _) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  have h0 : (fun x => (ξ.1 x).1) =ᵐ[volume.restrict (domain P₀ P₁)] 0 :=
    (ae_restrict_iff' measurableSet_domain).2 ((ae_eq hp ξ).mono fun x h hx =>
      (h hx).symm.trans (by rw [hξ]; rfl))
  have h1 := ae_eq_zero_of_hasWeakPartial ((mem_sections_zero.1 ξ.2).1.congr h0 .rfl)
  have h2 := ae_eq_zero_of_hasWeakPartial ((mem_sections_zero.1 ξ.2).2.1.congr h0 .rfl)
  have h3 : ∀ᵐ x ∂volume.restrict (domain P₀ P₁), x ∈ interior (domain P₀ P₁) := by
    refine ae_restrict_of_ae_restrict_of_subset sdiff_subset ?_
    rw [← LP.restrict_interior_strip, interior_prod_eq, interior_Icc, interior_univ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod .univ)).mono fun x hx =>
      interior_maximal Ioo_prod_univ_subset_domain (isOpen_Ioo.prod isOpen_univ) hx
  refine Subtype.ext ((Lp.eq_zero_iff_ae_eq_zero).2
    ((withDensity_absolutelyContinuous _ _).ae_le ?_))
  filter_upwards [h0, ae_restrict_of_ae h1, ae_restrict_of_ae h2, h3] with x h h1 h2 h3
  have h4 := (hρ.pos x (interior_subset h3)).ne'
  exact Prod.ext h (Prod.ext ((smul_eq_zero_iff_right h4).1 (h1 h3))
    ((smul_eq_zero_iff_right h4).1 (h2 h3)))

omit [NormedSpace ℝ V] [CompleteSpace V] in
/-- The `L^p` norm of a map on small balls around a point tends to zero. -/
theorem tendsto_eLpNorm_closedBall {μ : Measure (ℝ × ℝ)} {f : ℝ × ℝ → V} (hf : MemLp f p μ)
    (hp' : p ≠ ∞) {y : ℝ × ℝ} (hy : μ {y} = 0) :
    Tendsto (fun r => eLpNorm f p (μ.restrict (Metric.cthickening r {y}))) (𝓝 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
  have h1 : ∀ s, MeasurableSet s → eLpNorm f p (μ.restrict s) =
      μ.withDensity (fun x => ‖f x‖ₑ ^ p.toReal) s ^ (1 / p.toReal) := fun s hs => by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp', withDensity_apply _ hs]
  have h2 : (fun r => eLpNorm f p (μ.restrict (Metric.cthickening r {y}))) = fun r =>
      μ.withDensity (fun x => ‖f x‖ₑ ^ p.toReal) (Metric.cthickening r {y}) ^ (1 / p.toReal) :=
    funext fun r => h1 _ Metric.isClosed_cthickening.measurableSet
  have h3 : μ.withDensity (fun x => ‖f x‖ₑ ^ p.toReal) univ ≠ ∞ := by
    rw [withDensity_apply _ .univ, setLIntegral_univ]
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp' hf.2).ne
  have h4 := tendsto_measure_cthickening_of_isClosed
    ⟨1, one_pos, measure_ne_top_of_subset (subset_univ _) h3⟩ (isClosed_singleton (x := y))
  rw [withDensity_absolutelyContinuous _ _ hy] at h4
  rw [h2]
  have h5 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp h4
  rwa [ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hp0 hp'))] at h5

/-- Sections of class `W^{1,p}`, `2 < p < ∞`, tend to zero at the punctures. -/
theorem tendsto_puncture (hp : 2 < p) (hp' : p ≠ ∞) (ξ : sections hρ 0 F₀ F₁ p) {y : ℝ × ℝ}
    (hy : y ∈ {0} ×ˢ (P₀ : Set ℝ) ∪ {1} ×ˢ P₁) :
    Tendsto (continuousRepresentative hp ξ) (comap Subtype.val (𝓝 y)) (𝓝 0) := by
  obtain ⟨e, he⟩ := exists_jetEquiv_factor (p := p) hρ F₀ F₁
  obtain ⟨C, hC, h⟩ := exists_enorm_le (V := V) P₀ P₁ hp hp'
  obtain ⟨-, -, u, hu, hξ, -⟩ := mem_sections_zero.1 ξ.2
  obtain ⟨h₀, h₁, h₂⟩ := he ξ.1 ξ.2
  have h0 : area P₀ P₁ (factor P₀ P₁) {y} = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_singleton y)
  have h3 : Tendsto (fun x : ℝ × ℝ => 9 * ‖x - y‖) (𝓝 y) (𝓝 0) := by
    have h4 : Continuous fun x : ℝ × ℝ => 9 * ‖x - y‖ := by fun_prop
    simpa using h4.tendsto y
  have h4 := ENNReal.Tendsto.const_mul (a := C)
    ((tendsto_eLpNorm_closedBall (Lp.memLp (e ξ.1)) hp' h0).comp (h3.comp
      (tendsto_comap (f := (Subtype.val : domain P₀ P₁ → ℝ × ℝ)))))
    (Or.inr hC)
  rw [mul_zero] at h4
  refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h4 (fun _ => zero_le) fun x => ?_)
  dsimp only
  rw [apply_eq hp ξ hu hξ x]
  refine (h _ (Lp.memLp (e ξ.1)) h₁ h₂ u hu (h₀.trans hξ) x x.2).trans (mul_le_mul_right
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ ?_)) _)
  rw [Function.comp_apply, Metric.cthickening_singleton _ (by positivity)]
  refine Metric.closedBall_subset_closedBall' ?_
  rw [dist_eq_norm]
  linarith [inv_factor_le x.2 hy]

/-- A bump around the point `(1/2, 0)` is a section for the puncture `(0, 0)` and zero boundary
values, and it is its continuous representative. -/
theorem bump (hρ : HasStripLikeEnds {0} ∅ ρ) :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    ∀ φ : ContDiffBump ((1 / 2, 0) : ℝ × ℝ), φ.rOut ≤ 1 / 2 →
      ∃ ξ : sections hρ 0 (fun _ => (⊥ : Submodule ℝ ℝ)) (fun _ => ⊥) 3,
        (fun x => (ξ.1 x).1) =ᵐ[volume.restrict (domain {0} ∅)] φ ∧
          ∀ x, continuousRepresentative (by norm_num) ξ x = φ x := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  intro φ hφ
  have h0 : ∀ s t : ℝ, 1 / 2 ≤ |s - 1 / 2| → φ (s, t) = 0 := fun s t h =>
    φ.zero_of_le_dist (hφ.trans (h.trans (by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_left _ _)))
  obtain ⟨ξ, hξ, h⟩ := Sanity.exists_mem_sections (hρ := hρ) (F₀ := fun _ => ⊥)
    (F₁ := fun _ => ⊥) (p := 3) φ.contDiff φ.hasCompactSupport (fun t _ => h0 0 t (by norm_num))
    (fun t _ => h0 1 t (by norm_num)) (fun t => h0 0 t (by norm_num))
    (fun t => h0 1 t (by norm_num)) (by norm_num) (by norm_num)
  exact ⟨⟨ξ, hξ⟩, h, fun x => apply_eq _ ⟨ξ, hξ⟩ φ.continuous.continuousOn h x⟩

end Published2.PuncturedStrip.ContinuousRepresentativeSanity

end
