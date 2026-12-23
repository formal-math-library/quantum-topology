/-
Tests for weak derivatives.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.Links2.Analysis.NowhereMeasurable
import Canon.Published2.WeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Tests for weak derivatives

A weak derivative is unique up to a null set.  Continuously differentiable functions have their
derivatives as weak derivatives, and so have Lipschitz functions the derivatives that exist almost
everywhere; the absolute value has the sign.  A function with a jump has no weak derivative.
-/

namespace Published2.WeakDerivative.Sanity

open MeasureTheory Set Filter
open scoped ContDiff Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {U : Set E} {v : E} {f f' g g' : E → V}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
  [CompleteSpace V] in
/-- A locally integrable function times a continuous one with compact support is integrable. -/
theorem integrable_smul_of_tsupport_subset (hf : LocallyIntegrableOn f U) {w : E → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ U) :
    Integrable fun x => w x • f x := by
  have h1 : IntegrableOn (fun x => w x • f x) (tsupport w) :=
    (hf.integrableOn_compact_subset hs hc).continuousOn_smul hw.continuousOn hc
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  exact subset_tsupport w fun h0 => hx (by simp [h0])

/-- Property. **Uniqueness.**  Two weak derivatives of a function agree almost everywhere. -/
theorem ae_eq_of_isWeakDerivOn (h : IsWeakDerivOn U v f g) (h' : IsWeakDerivOn U v f g') :
    ∀ᵐ x, x ∈ U → g x = g' x := by
  have h1 := h.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun x => g x - g' x)
    (h.locallyIntegrableOn_deriv.sub h'.locallyIntegrableOn_deriv) fun w hw hc hs => by
      have h2 := integrable_smul_of_tsupport_subset h.locallyIntegrableOn_deriv hw.continuous hc hs
      have h3 := integrable_smul_of_tsupport_subset h'.locallyIntegrableOn_deriv hw.continuous hc hs
      simp only [smul_sub]
      rw [integral_sub h2 h3, h.integral_smul w hw hc hs, h'.integral_smul w hw hc hs, sub_self]
  filter_upwards [h1] with x hx hxU using sub_eq_zero.1 (hx hxU)

/-- Property. A continuously differentiable function has its derivative as weak derivative. -/
theorem isWeakDerivOn_fderiv (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (v : E) :
    IsWeakDerivOn U v f fun x => fderiv ℝ f x v := by
  have h1 : LocallyIntegrableOn f U := hf.continuousOn.locallyIntegrableOn hU.measurableSet
  have h2 : LocallyIntegrableOn (fun x => fderiv ℝ f x v) U :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn hU.measurableSet
  refine ⟨hU, h1, h2, fun w hw hc hs => ?_⟩
  have hw' : Continuous fun x => fderiv ℝ w x v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  refine integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (integrable_smul_of_tsupport_subset h1 hw' (hc.fderiv_apply ℝ v) ?_)
    (integrable_smul_of_tsupport_subset h2 hw.continuous hc hs)
    (integrable_smul_of_tsupport_subset h1 hw.continuous hc hs)
    (fun x _ => hw.differentiable (by simp) x)
    fun x hx => (hf.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero
  exact (tsupport_fderiv_apply_subset ℝ v).trans hs

/-- Property. A weak derivative on an open set is one on every smaller open set. -/
theorem isWeakDerivOn_mono (h : IsWeakDerivOn U v f g) {U' : Set E} (hU' : IsOpen U')
    (hs : U' ⊆ U) : IsWeakDerivOn U' v f g :=
  ⟨hU', h.locallyIntegrableOn.mono_set hs, h.locallyIntegrableOn_deriv.mono_set hs,
    fun w hw hc hw' => h.integral_smul w hw hc (hw'.trans hs)⟩

/-- Property. Only the values on the open set matter, and those up to a null set. -/
theorem isWeakDerivOn_congr (h : IsWeakDerivOn U v f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : IsWeakDerivOn U v f' g' := by
  have hloc : ∀ {k k' : E → V}, LocallyIntegrableOn k U → k =ᵐ[volume.restrict U] k' →
      LocallyIntegrableOn k' U := fun hk hkk x hx => by
    obtain ⟨s, hs, hi⟩ := hk x hx
    exact ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin, (hi.mono_set inter_subset_left).congr
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hkk)⟩
  have hint : ∀ {w : E → ℝ} {k k' : E → V}, tsupport w ⊆ U → k =ᵐ[volume.restrict U] k' →
      ∫ x, w x • k x = ∫ x, w x • k' x := fun {w k k'} hs hk => by
    have h1 := (ae_restrict_iff' h.isOpen.measurableSet).1 hk
    refine integral_congr_ae (h1.mono fun x hx => ?_)
    by_cases hxU : x ∈ U
    · exact congrArg (w x • ·) (hx hxU)
    · simp only [image_eq_zero_of_notMem_tsupport fun h => hxU (hs h), zero_smul]
  refine ⟨h.isOpen, hloc h.locallyIntegrableOn hf, hloc h.locallyIntegrableOn_deriv hg,
    fun w hw hc hs => ?_⟩
  rw [← hint hs hg, ← hint ((tsupport_fderiv_apply_subset ℝ v).trans hs) hf]
  exact h.integral_smul w hw hc hs

/-- Property. Weak derivatives are carried along by linear changes of coordinates, and so do not
depend on the measure. -/
theorem isWeakDerivOn_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (L : F ≃L[ℝ] E) {u : F} (h : IsWeakDerivOn U (L u) f g) :
    IsWeakDerivOn (L ⁻¹' U) u (f ∘ L) (g ∘ L) := by
  have hL : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have : ((volume : Measure F).map L).IsAddHaarMeasure := L.isAddHaarMeasure_map _
  obtain ⟨c, hc⟩ : ∃ c : NNReal, (volume : Measure F).map L = c • (volume : Measure E) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hloc : ∀ {k : E → V}, LocallyIntegrableOn k U → LocallyIntegrableOn (k ∘ L) (L ⁻¹' U) :=
    fun {k} hk x hx => by
      obtain ⟨s, hs, hi⟩ := hk (L x) hx
      refine ⟨L ⁻¹' s, (L.continuous.continuousWithinAt.tendsto_nhdsWithin
        (mapsTo_preimage L U)) hs, (hL.integrableOn_map_iff).1 ?_⟩
      rw [hc, IntegrableOn, Measure.restrict_smul]
      exact hi.smul_measure_nnreal
  have hint : ∀ k : E → V, ∫ y, k (L y) = c • ∫ z, k z := fun k => by
    rw [← hL.integral_map, hc, integral_smul_nnreal_measure]
  refine ⟨h.isOpen.preimage L.continuous, hloc h.locallyIntegrableOn,
    hloc h.locallyIntegrableOn_deriv, fun w hw hc hs => ?_⟩
  have hsupp : tsupport (w ∘ L.symm) ⊆ U := fun z hz => by
    have h1 := hs ((tsupport_comp_eq_preimage w L.symm.toHomeomorph).subset hz)
    exact (L.apply_symm_apply z).subst (motive := (· ∈ U)) h1
  have h1 := h.integral_smul (w ∘ L.symm) (hw.comp L.symm.contDiff)
    (hc.comp_homeomorph L.symm.toHomeomorph) hsupp
  have h2 := hint fun z => w (L.symm z) • g z
  have h3 := hint fun z => fderiv ℝ (w ∘ L.symm) z (L u) • f z
  simp only [L.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h1 h2 h3
  exact h2.trans ((congrArg (c • ·) h1).trans ((smul_neg _ _).trans (congrArg Neg.neg h3.symm)))

/-- Property. The link with the weak derivatives on domains of the plane that define the Sobolev
spaces of maps on a strip. -/
theorem hasWeakPartial_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U) {v : ℝ × ℝ} (hv : v ≠ 0)
    {f g : ℝ × ℝ → V} : FloerAnalysis.HasWeakPartial U v f g ↔ IsWeakDerivOn U v f g := by
  have hint : ∀ (w : ℝ × ℝ → ℝ) (k : ℝ × ℝ → V), tsupport w ⊆ U →
      ∫ x in U, w x • k x = ∫ x, w x • k x := fun w k hs =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_smul]
  have hsd : ∀ {w : ℝ × ℝ → ℝ}, tsupport w ⊆ U → tsupport (fun x => fderiv ℝ w x v) ⊆ U :=
    fun hs => (tsupport_fderiv_apply_subset ℝ v).trans hs
  constructor
  · intro h
    have hbump : ∀ x ∈ U, ∃ b : ContDiffBump x, tsupport b ⊆ U ∧ Metric.ball x b.rIn ⊆ U :=
      fun x hx => by
        obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
        exact ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, by rwa [ContDiffBump.tsupport_eq],
          (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (half_le_self hr.le))).trans hrU⟩
    refine ⟨hU, fun x hx => ?_, fun x hx => ?_, fun w hw hc hs => ?_⟩
    · obtain ⟨b, hb, hbU⟩ := hbump x hx
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
      have h1 := (h (fun y => ℓ y * b y) (ℓ.contDiff.mul b.contDiff) b.hasCompactSupport.mul_left
        (by rw [hU.interior_eq]; exact tsupport_mul_subset_right.trans hb)).2.1
      refine ⟨Metric.ball x b.rIn, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x b.rIn_pos),
        (h1.mono_set hbU).congr_fun (fun y hy => ?_) measurableSet_ball⟩
      have h2 : (fun z => ℓ z * b z) =ᶠ[𝓝 y] ℓ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), mul_one]
      simp only [h2.fderiv_eq, ContinuousLinearMap.fderiv, hℓ, one_smul]
    · obtain ⟨b, hb, hbU⟩ := hbump x hx
      have h1 := (h b b.contDiff b.hasCompactSupport (by rwa [hU.interior_eq])).1
      refine ⟨Metric.ball x b.rIn, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x b.rIn_pos),
        (h1.mono_set hbU).congr_fun (fun y hy => ?_) measurableSet_ball⟩
      simp only [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
    · have h1 := (h w hw hc (by rwa [hU.interior_eq])).2.2
      rwa [hint w g hs, hint _ f (hsd hs)] at h1
  · intro h w hw hc hs
    rw [hU.interior_eq] at hs
    have hw' : Continuous fun x => fderiv ℝ w x v :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    refine ⟨(integrable_smul_of_tsupport_subset h.locallyIntegrableOn_deriv hw.continuous hc
      hs).integrableOn, (integrable_smul_of_tsupport_subset h.locallyIntegrableOn hw'
      (hc.fderiv_apply ℝ v) (hsd hs)).integrableOn, ?_⟩
    rw [hint w g hs, hint _ f (hsd hs)]
    exact h.integral_smul w hw hc hs

end General

/-- Property. **A Lipschitz function has a weak derivative**, its derivative in the direction `v`,
which exists almost everywhere. -/
theorem isWeakDerivOn_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {f : E → ℝ} {C : NNReal} (hf : LipschitzWith C f) (v : E) :
    IsWeakDerivOn univ v f fun x => lineDeriv ℝ f x v := by
  refine ⟨isOpen_univ, hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    (hf.locallyIntegrable_lineDeriv v).locallyIntegrableOn _, fun w hw hc _ => ?_⟩
  obtain ⟨D, hD⟩ := (hw.of_le (by norm_cast)).lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h1 := hf.integral_lineDeriv_mul_eq (μ := volume) hD hc v
  simp only [smul_eq_mul]
  rw [← integral_neg]
  refine (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans
    (h1.trans (integral_congr_ae (.of_forall fun x => ?_)))
  show lineDeriv ℝ w x (-v) * f x = -(fderiv ℝ w x v * f x)
  rw [(hw.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg, neg_mul]

/-- Example. The absolute value has the weak derivative `1` for `x > 0` and `-1` for `x < 0`. -/
theorem isWeakDerivOn_abs :
    IsWeakDerivOn univ 1 (fun x : ℝ => |x|) fun x => if 0 < x then 1 else -1 := by
  have h1 : LipschitzWith 1 fun x : ℝ => |x| := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using abs_abs_sub_abs_le x y
  refine isWeakDerivOn_congr (isWeakDerivOn_of_lipschitzWith h1 1) .rfl ?_
  rw [Measure.restrict_univ]
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [if_neg h.not_gt]
    have h2 := (hasDerivAt_abs_neg h).hasFDerivAt.hasLineDerivAt 1
    simpa using h2.lineDeriv
  · rw [if_pos h]
    have h2 := (hasDerivAt_abs_pos h).hasFDerivAt.hasLineDerivAt 1
    simpa using h2.lineDeriv

/-- Non-example. The function that jumps from `0` to `1` at zero has no weak derivative. -/
theorem not_isWeakDerivOn_jump (g : ℝ → ℝ) :
    ¬ IsWeakDerivOn univ 1 (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) g := by
  intro h
  have h0 : ∀ {U : Set ℝ} {c : ℝ}, IsOpen U →
      (∀ x ∈ U, (if 0 < x then (1 : ℝ) else 0) = c) → ∀ᵐ x, x ∈ U → g x = 0 := fun hU hc => by
    refine ae_eq_of_isWeakDerivOn (isWeakDerivOn_congr (isWeakDerivOn_mono h hU (subset_univ _))
      ((ae_restrict_iff' hU.measurableSet).2 (.of_forall hc)) .rfl) ?_
    simpa using isWeakDerivOn_fderiv hU (contDiffOn_const (c := _)) (1 : ℝ)
  have h1 := h0 isOpen_Ioi fun x hx => if_pos (mem_Ioi.1 hx)
  have h2 := h0 isOpen_Iio fun x hx => if_neg (mem_Iio.1 hx).not_gt
  have h3 : g =ᵐ[volume] 0 := by
    filter_upwards [h1, h2, compl_mem_ae_iff.2 (measure_singleton (μ := volume) (0 : ℝ))]
      with x hx hx' hx0
    exact (lt_or_gt_of_ne (show x ≠ 0 from hx0)).elim hx' hx
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h4 := h.integral_smul b b.contDiff b.hasCompactSupport (subset_univ _)
  rw [integral_congr_ae (h3.mono fun x hx => congrArg (b x • ·) hx)] at h4
  simp only [Pi.zero_apply, smul_zero, integral_zero] at h4
  have h5 := b.hasCompactSupport.integral_Ioi_deriv_eq (b.contDiff (n := 1)) 0
  have h6 : ∫ x, fderiv ℝ b x 1 • (if 0 < x then (1 : ℝ) else 0) = ∫ x in Ioi 0, deriv b x := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [indicator_apply]
  rw [h6, h5, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h4
  norm_num at h4

/-- Non-example. A function that is measurable on no set of positive measure, so that its integrals
are zero by default, has no weak derivative and is none. -/
theorem not_isWeakDerivOn_basisVector (v : ℝ) (k : ℝ → lp (fun _ : ℝ => ℝ) 2) :
    ¬ IsWeakDerivOn univ v NowhereMeasurable.basisVector k ∧
      ¬ IsWeakDerivOn univ v k NowhereMeasurable.basisVector := by
  have h0 : ¬ LocallyIntegrableOn (NowhereMeasurable.basisVector (E := ℝ)) univ := fun h => by
    obtain ⟨s, hs, hi⟩ := h 0 (mem_univ 0)
    have h1 := NowhereMeasurable.ae_eq_zero_of_aestronglyMeasurable_smul (φ := fun _ => 1)
      (by simpa using hi.aestronglyMeasurable)
    have h2 : volume s = 0 := by simpa [EventuallyEq] using h1
    exact (Measure.measure_pos_of_mem_nhds volume (nhdsWithin_univ (0 : ℝ) ▸ hs)).ne' h2
  exact ⟨fun h => h0 h.locallyIntegrableOn, fun h => h0 h.locallyIntegrableOn_deriv⟩

section Gradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] {U : Set (ι → ℝ)} {f : (ι → ℝ) → V}
  {g : ι → (ι → ℝ) → V}

/-- Property. The partial derivatives of a continuously differentiable function form its weak
gradient. -/
theorem isWeakGradientOn_fderiv (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    IsWeakGradientOn U f fun i x => fderiv ℝ f x (Pi.single i 1) :=
  fun _ => isWeakDerivOn_fderiv hU hf _

/-- Example. The weak gradient of a coordinate is the corresponding vector of the standard basis. -/
theorem isWeakGradientOn_apply (j : ι) :
    IsWeakGradientOn univ (fun x : ι → ℝ => x j) fun i _ => if i = j then 1 else 0 := by
  have h := isWeakGradientOn_fderiv isOpen_univ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff.contDiffOn
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply,
    eq_comm (a := j)] at h
  exact h

/-- Property. A weak gradient gives the weak derivatives in all directions. -/
theorem isWeakDerivOn_of_isWeakGradientOn [Nonempty ι] (h : IsWeakGradientOn U f g) (v : ι → ℝ) :
    IsWeakDerivOn U v f fun x => ∑ i, v i • g i x := by
  have h0 := h (Classical.arbitrary ι)
  refine ⟨h0.isOpen, h0.locallyIntegrableOn, ?_, fun w hw hc hs => ?_⟩
  · have h1 : ∀ s : Finset ι, LocallyIntegrableOn (fun x => ∑ i ∈ s, v i • g i x) U := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrable_zero (μ := volume)).locallyIntegrableOn U
      | insert i s hi hs =>
        simp only [Finset.sum_insert hi]
        exact ((h i).locallyIntegrableOn_deriv.smul (v i)).add hs
    exact h1 Finset.univ
  · have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hw' : ∀ i, Continuous fun x => fderiv ℝ w x (Pi.single i 1) := fun i =>
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have h1 : ∀ x, fderiv ℝ w x v • f x = ∑ i, v i • fderiv ℝ w x (Pi.single i 1) • f x :=
      fun x => by
        conv_lhs => rw [hv, map_sum, Finset.sum_smul]
        simp only [map_smul, smul_assoc]
    simp only [h1, Finset.smul_sum, smul_comm (w _)]
    rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul, (h i).integral_smul w hw hc hs, integral_smul, smul_neg]
    · exact fun i _ => (integrable_smul_of_tsupport_subset h0.locallyIntegrableOn (hw' i)
        (hc.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans hs)).smul (v i)
    · exact fun i _ => (integrable_smul_of_tsupport_subset (h i).locallyIntegrableOn_deriv
        hw.continuous hc hs).smul (v i)

end Gradient

/-- Non-example. The function on the line that jumps from `0` to `1` at zero has no weak
gradient. -/
theorem not_isWeakGradientOn_jump (g : Fin 1 → (Fin 1 → ℝ) → ℝ) :
    ¬ IsWeakGradientOn univ (fun x : Fin 1 → ℝ => if 0 < x 0 then (1 : ℝ) else 0) g := fun h => by
  have h1 : IsWeakDerivOn univ ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm 1)
      (fun x : Fin 1 → ℝ => if 0 < x 0 then (1 : ℝ) else 0) (g 0) := by
    convert h 0
    ext i
    simp [Subsingleton.elim i 0]
  exact not_isWeakDerivOn_jump _ (isWeakDerivOn_comp _ h1)

end Published2.WeakDerivative.Sanity
