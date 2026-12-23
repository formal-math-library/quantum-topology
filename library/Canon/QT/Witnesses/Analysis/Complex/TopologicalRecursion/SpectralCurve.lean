import Canon.Analysis.Complex.TopologicalRecursion.SpectralCurve
import Canon.Analysis.Complex.TopologicalRecursion.SpectralCurve.Sanity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Complex Filter Topology Manifold OnePoint RandomMatrix
open scoped Real

namespace QT.Witnesses.Analysis.Complex.TopologicalRecursion.SpectralCurve

open _root_.RandomMatrix.SpectralCurveSanity

/-- The affine coordinate `z` of a point of `ℂP¹` (`∞ ↦ 0`, junk). -/
def affine (p : OnePoint ℂ) : ℂ := p.elim 0 id

@[simp] theorem affine_coe (z : ℂ) : affine (z : OnePoint ℂ) = z := rfl

@[simp] theorem affine_infty : affine ∞ = 0 := rfl

/-- The chart of `ℂP¹` at its finite points: the affine coordinate on `ℂ = ℂP¹ ∖ {∞}`. -/
def affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := affine
  invFun := (↑)
  source := {∞}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' z _ := Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  left_inv' p hp := by
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    rfl
  right_inv' _ _ := rfl
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_of_forall_continuousAt fun p hp => ?_
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    exact continuousAt_coe.2 continuousAt_id
  continuousOn_invFun := continuous_coe.continuousOn

@[simp] theorem affineChart_apply (p : OnePoint ℂ) : affineChart p = affine p := rfl

@[simp] theorem affineChart_symm_apply (z : ℂ) : affineChart.symm z = (z : OnePoint ℂ) := rfl

theorem affineChart_source : affineChart.source = {∞}ᶜ := rfl

/-- The coordinate `w = 1/z` at `∞`: `∞ ↦ 0`, `z ↦ z⁻¹` (so `0 ↦ 0`, junk: `0` is not in the
source of the chart). -/
def invCoord (p : OnePoint ℂ) : ℂ := p.elim 0 fun z => z⁻¹

/-- The inverse of `invCoord`: `0 ↦ ∞`, `w ↦ w⁻¹`. -/
def invCoordSymm (w : ℂ) : OnePoint ℂ := if w = 0 then ∞ else ((w⁻¹ : ℂ) : OnePoint ℂ)

@[simp] theorem invCoord_coe (z : ℂ) : invCoord (z : OnePoint ℂ) = z⁻¹ := rfl

@[simp] theorem invCoord_infty : invCoord ∞ = 0 := rfl

theorem invCoordSymm_zero : invCoordSymm 0 = ∞ := by simp [invCoordSymm]

theorem invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) :
    invCoordSymm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by simp [invCoordSymm, hw]

/-- `z⁻¹ → 0` as `z → ∞` in `ℂ`. -/
theorem tendsto_invCoord_coe :
    Tendsto (invCoord ∘ ((↑) : ℂ → OnePoint ℂ)) (coclosedCompact ℂ) (𝓝 (invCoord ∞)) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, invCoord_infty]
  exact Filter.tendsto_inv₀_cobounded

/-- `w⁻¹ → ∞` as `w → 0`, `w ≠ 0`. -/
theorem tendsto_inv_coclosedCompact :
    Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact Filter.tendsto_inv₀_nhdsNE_zero

theorem continuousAt_invCoord {p : OnePoint ℂ} (hp : p ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContinuousAt invCoord p := by
  by_cases h : p = ∞
  · subst h
    exact continuousAt_infty'.2 tendsto_invCoord_coe
  · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
    have hz : z ≠ 0 := fun hz => hp (by rw [hz])
    exact continuousAt_coe.2 (continuousAt_inv₀ hz)

theorem continuousAt_invCoordSymm_zero : ContinuousAt invCoordSymm 0 := by
  have h1 : Tendsto invCoordSymm (𝓝[≠] (0 : ℂ)) (𝓝 ∞) := by
    refine (tendsto_coe_infty.comp tendsto_inv_coclosedCompact).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invCoordSymm_of_ne hw).symm
  rw [ContinuousAt, invCoordSymm_zero, ← nhdsNE_sup_pure (0 : ℂ), Filter.tendsto_sup]
  exact ⟨h1, by simpa only [invCoordSymm_zero] using tendsto_pure_nhds invCoordSymm 0⟩

theorem continuousAt_invCoordSymm_of_ne {w : ℂ} (hw : w ≠ 0) : ContinuousAt invCoordSymm w := by
  have h : ContinuousAt (fun v : ℂ => ((v⁻¹ : ℂ) : OnePoint ℂ)) w :=
    continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds hw] with v hv
  exact (invCoordSymm_of_ne hv).symm

theorem continuous_invCoordSymm : Continuous invCoordSymm :=
  continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w = 0
    · subst hw
      exact continuousAt_invCoordSymm_zero
    · exact continuousAt_invCoordSymm_of_ne hw

/-- The chart of `ℂP¹` at `∞`: the coordinate `w = 1/z` on `ℂP¹ ∖ {0}`. -/
def invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun := invCoord
  invFun := invCoordSymm
  source := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' w _ := by
    refine Set.mem_compl_singleton_iff.2 ?_
    by_cases hw : w = 0
    · rw [hw, invCoordSymm_zero]
      exact infty_ne_coe 0
    · rw [invCoordSymm_of_ne hw]
      exact fun h => hw (inv_eq_zero.1 (coe_eq_coe.1 h))
  left_inv' p hp := by
    have hp' := Set.mem_compl_singleton_iff.1 hp
    by_cases h : p = ∞
    · subst h
      simp only [invCoord_infty, invCoordSymm_zero]
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      have hz : z ≠ 0 := fun hz => hp' (by rw [hz])
      rw [invCoord_coe, invCoordSymm_of_ne (inv_ne_zero hz), inv_inv]
  right_inv' w _ := by
    by_cases hw : w = 0
    · simp only [hw, invCoordSymm_zero, invCoord_infty]
    · rw [invCoordSymm_of_ne hw, invCoord_coe, inv_inv]
  open_source := isOpen_compl_singleton
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_of_forall_continuousAt fun _ hp =>
    continuousAt_invCoord (Set.mem_compl_singleton_iff.1 hp)
  continuousOn_invFun := continuous_invCoordSymm.continuousOn

@[simp] theorem invChart_apply (p : OnePoint ℂ) : invChart p = invCoord p := rfl

@[simp] theorem invChart_symm_apply (w : ℂ) : invChart.symm w = invCoordSymm w := rfl

theorem invChart_source : invChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ := rfl

/-- The atlas `{affineChart, invChart}` of `ℂP¹`; the chart at a finite point is the affine
chart, the chart at `∞` is `w = 1/z`. -/
instance : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {affineChart, invChart}
  chartAt p := p.elim invChart fun _ => affineChart
  mem_chart_source p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_compl_singleton_iff.2 (infty_ne_coe 0)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_compl_singleton_iff.2 (coe_ne_infty z)
  chart_mem_atlas p := by
    by_cases h : p = ∞
    · subst h
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 h
      exact Set.mem_insert _ _

theorem chartAt_infty : chartAt ℂ (∞ : OnePoint ℂ) = invChart := rfl

theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = affineChart := rfl

/-- A chart composed with its own inverse is the identity on its domain. -/
theorem contDiffOn_symm_trans_self (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    ContDiffOn ℂ ⊤ (e.symm.trans e) (e.symm.trans e).source :=
  contDiffOn_id.congr fun z hz => by
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact e.right_inv hz.1

theorem ne_zero_of_mem_source_affine_inv {z : ℂ}
    (hz : z ∈ (affineChart.symm.trans invChart).source) : z ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hz
  have h2 := hz.2
  rw [Set.mem_preimage, affineChart_symm_apply, invChart_source] at h2
  exact h2 (Set.mem_singleton _)

theorem ne_zero_of_mem_source_inv_affine {w : ℂ}
    (hw : w ∈ (invChart.symm.trans affineChart).source) : w ≠ 0 := by
  rintro rfl
  rw [OpenPartialHomeomorph.trans_source] at hw
  have h2 := hw.2
  rw [Set.mem_preimage, invChart_symm_apply, invCoordSymm_zero, affineChart_source] at h2
  exact h2 (Set.mem_singleton _)

/-- The transition `z ↦ w = 1/z` from the affine chart to the chart at `∞` is analytic. -/
theorem contDiffOn_affine_inv :
    ContDiffOn ℂ ⊤ (affineChart.symm.trans invChart) (affineChart.symm.trans invChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hz =>
    ne_zero_of_mem_source_affine_inv hz).congr fun _ _ => rfl

/-- The transition `w ↦ z = 1/w` from the chart at `∞` to the affine chart is analytic. -/
theorem contDiffOn_inv_affine :
    ContDiffOn ℂ ⊤ (invChart.symm.trans affineChart) (invChart.symm.trans affineChart).source :=
  ((contDiffOn_inv ℂ : ContDiffOn ℂ ⊤ (Inv.inv : ℂ → ℂ) {0}ᶜ).mono fun _ hw =>
    ne_zero_of_mem_source_inv_affine hw).congr fun w hw => by
      rw [OpenPartialHomeomorph.trans_apply, invChart_symm_apply,
        invCoordSymm_of_ne (ne_zero_of_mem_source_inv_affine hw), affineChart_apply, affine_coe]

/-- `ℂP¹` is a complex-analytic manifold: the transitions are `z ↦ z⁻¹` on `ℂ ∖ {0}`. -/
instance : IsManifold 𝓘(ℂ) ⊤ (OnePoint ℂ) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ⊤ (OnePoint ℂ) fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  change e ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he
  change e' ∈ ({affineChart, invChart} : Set (OpenPartialHomeomorph (OnePoint ℂ) ℂ)) at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_symm_trans_self _
  · exact contDiffOn_affine_inv
  · exact contDiffOn_inv_affine
  · exact contDiffOn_symm_trans_self _

example : CompactSpace (OnePoint ℂ) := inferInstance
example : T2Space (OnePoint ℂ) := inferInstance

/-- The function `F(z)` on `ℂP¹` (junk `0` at `∞`). -/
def ext (F : ℂ → ℂ) (p : OnePoint ℂ) : ℂ := p.elim 0 F

@[simp] theorem ext_coe (F : ℂ → ℂ) (z : ℂ) : ext F (z : OnePoint ℂ) = F z := rfl

@[simp] theorem ext_infty (F : ℂ → ℂ) : ext F ∞ = 0 := rfl

theorem extChartAt_coe_apply (a : ℂ) : extChartAt 𝓘(ℂ) (a : OnePoint ℂ) a = a := rfl

theorem extChartAt_infty_apply : extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞ = 0 := rfl

/-- In the affine chart at a finite point, `ext F` reads as `F`. -/
theorem ext_comp_extChartAt_symm_coe (F : ℂ → ℂ) (a : ℂ) :
    ext F ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = F :=
  funext fun _ => rfl

/-- In the chart `w = 1/z` at `∞`, `ext F` reads as `w ↦ F w⁻¹` when `F 0 = 0`. -/
theorem ext_comp_extChartAt_symm_infty (F : ℂ → ℂ) (hF : F 0 = 0) :
    ext F ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => F w⁻¹ := by
  funext w
  show ext F (invCoordSymm w) = F w⁻¹
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, ext_infty, inv_zero, hF]
  · rw [invCoordSymm_of_ne hw, ext_coe]

/-- `w⁻¹` is not holomorphic at `0`: otherwise `w · w⁻¹` would be continuous at `0`, but it is
`1` off `0` and `0` at `0`. -/
theorem not_analyticAt_inv_zero : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹) 0 := by
  intro h
  have : (𝓝[≠] (0 : ℂ)).NeBot := Module.punctured_nhds_neBot ℝ ℂ 0
  have h1 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 (0 * (0 : ℂ)⁻¹)) :=
    (continuousAt_id.mul h.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => w * w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun w hw =>
        (mul_inv_cancel₀ (Set.mem_compl_singleton_iff.1 hw)).symm)
  have := tendsto_nhds_unique h1 h2
  simp at this

/-- A function `f` with `w⁻¹ = α f(w) + β w` has a pole at `0`. -/
theorem not_analyticAt_of_inv_eq {f : ℂ → ℂ} (α β : ℂ) (hw : ∀ w, w⁻¹ = α * f w + β * w) :
    ¬ AnalyticAt ℂ f 0 := fun hf =>
  not_analyticAt_inv_zero
    (((analyticAt_const.mul hf).add (analyticAt_const.mul analyticAt_id)).congr
      (Filter.Eventually.of_forall fun w => (hw w).symm))

theorem not_analyticAt_add_inv : ¬ AnalyticAt ℂ (fun w : ℂ => w + w⁻¹) 0 :=
  not_analyticAt_of_inv_eq 1 (-1) fun w => by ring

theorem not_analyticAt_inv_add : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹ + w) 0 :=
  not_analyticAt_of_inv_eq 1 (-1) fun w => by ring

theorem analyticAt_add_inv {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ => w + w⁻¹) z :=
  analyticAt_id.add (analyticAt_id.inv hz)

/-- The loop `t ↦ e^{ct}`; for `c = -2πi` the unit circle run clockwise once. -/
def circ (c : ℂ) (t : ℝ) : ℂ := cexp (c * t)

theorem circ_ne_zero (c : ℂ) (t : ℝ) : circ c t ≠ 0 := Complex.exp_ne_zero _

theorem circ_zero (c : ℂ) : circ c 0 = 1 := by simp [circ]

theorem continuous_circ (c : ℂ) : Continuous (circ c) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

theorem contDiff_circ (c : ℂ) : ContDiff ℝ 1 (circ c) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem hasDerivAt_circ (c : ℂ) (t : ℝ) : HasDerivAt (circ c) (c * circ c t) t := by
  have h : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul c)
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem hasDerivAt_circ_inv (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (circ c s)⁻¹) (-(c * (circ c t)⁻¹)) t := by
  have h := (hasDerivAt_circ c t).inv (circ_ne_zero c t)
  rwa [neg_div, pow_two, mul_div_mul_right _ _ (circ_ne_zero c t), div_eq_mul_inv] at h

/-- `∫₀¹ e^{2ct} dt = 0` when `e^{2c} = 1`. -/
theorem integral_circ_sq {c : ℂ} (hc0 : c ≠ 0) (hc : cexp (2 * c) = 1) :
    ∫ t in (0 : ℝ)..1, circ c t ^ 2 = 0 := by
  have h : ∀ t : ℝ, circ c t ^ 2 = cexp (2 * c * t) := fun t => by
    rw [circ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [h, integral_exp_mul_complex (mul_ne_zero two_ne_zero hc0), ofReal_one,
    ofReal_zero, mul_one, mul_zero, hc, Complex.exp_zero, sub_self, zero_div]

/-- `∫₀¹ e^{-2ct} dt = 0` when `e^{2c} = 1`. -/
theorem integral_circ_inv_sq {c : ℂ} (hc0 : c ≠ 0) (hc : cexp (2 * c) = 1) :
    ∫ t in (0 : ℝ)..1, (circ c t)⁻¹ ^ 2 = 0 := by
  have h : ∀ t : ℝ, (circ c t)⁻¹ ^ 2 = cexp (-(2 * c) * t) := fun t => by
    rw [circ, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hc' : cexp (-(2 * c)) = 1 := by rw [Complex.exp_neg, hc, inv_one]
  simp only [h, integral_exp_mul_complex (neg_ne_zero.2 (mul_ne_zero two_ne_zero hc0)),
    ofReal_one, ofReal_zero, mul_one, mul_zero, hc', Complex.exp_zero, sub_self, zero_div]

/-- `∫₀¹ (α e^{2ct} + β + γ e^{-2ct}) dt = β` when `e^{2c} = 1`. -/
theorem integral_circ_laurent {c : ℂ} (hc0 : c ≠ 0) (hc : cexp (2 * c) = 1) (α β γ : ℂ) :
    ∫ t in (0 : ℝ)..1, (α * circ c t ^ 2 + β + γ * (circ c t)⁻¹ ^ 2) = β := by
  have h1 : IntervalIntegrable (fun t => α * circ c t ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_circ c).pow 2)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun _ : ℝ => β) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun t => γ * (circ c t)⁻¹ ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul (((continuous_circ c).inv₀ (circ_ne_zero c)).pow 2)).intervalIntegrable
      0 1
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_circ_sq hc0 hc, integral_circ_inv_sq hc0 hc, intervalIntegral.integral_const]
  simp

/-- `c = -2πi`. -/
def cw : ℂ := -(2 * π * I)

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem cw_ne_zero : cw ≠ 0 := neg_ne_zero.2 two_pi_I_ne_zero

theorem exp_two_cw : cexp (2 * cw) = 1 := by
  rw [show 2 * cw = ((-2 : ℤ) : ℂ) * (2 * π * I) by rw [cw]; push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-2)

theorem circ_cw_one : circ cw 1 = 1 := by
  rw [circ, ofReal_one, mul_one, cw, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem inv_two_pi_I_mul_neg_cw : (2 * π * I)⁻¹ * -cw = 1 := by
  rw [cw, neg_neg, inv_mul_cancel₀ two_pi_I_ne_zero]

/-- `x = z + 1/z`: poles of order one at `0` and `∞`, the two sheets over `x = ∞`. -/
def gX : OnePoint ℂ → ℂ := ext fun z => z + z⁻¹

/-- `y = (z - 1/z)/2`, so that `y² = x²/4 - 1`; the sheet `z → ∞` is the physical sheet
`y ∼ V'(x)/2 - T/x`. -/
def gY : OnePoint ℂ → ℂ := ext fun z => (z - z⁻¹) / 2

@[simp] theorem gX_coe (z : ℂ) : gX (z : OnePoint ℂ) = z + z⁻¹ := rfl

@[simp] theorem gY_coe (z : ℂ) : gY (z : OnePoint ℂ) = (z - z⁻¹) / 2 := rfl

theorem gX_comp_coe (a : ℂ) :
    gX ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = fun z : ℂ => z + z⁻¹ :=
  ext_comp_extChartAt_symm_coe _ a

theorem gY_comp_coe (a : ℂ) :
    gY ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = fun z : ℂ => (z - z⁻¹) / 2 :=
  ext_comp_extChartAt_symm_coe _ a

theorem gX_comp_infty :
    gX ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => w⁻¹ + w := by
  rw [gX, ext_comp_extChartAt_symm_infty (fun z : ℂ => z + z⁻¹) (by simp)]
  simp only [inv_inv]

theorem gY_comp_infty :
    gY ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => (w⁻¹ - w) / 2 := by
  rw [gY, ext_comp_extChartAt_symm_infty (fun z : ℂ => (z - z⁻¹) / 2) (by simp)]
  simp only [inv_inv]

theorem meromorphicAt_gX (p : OnePoint ℂ) :
    MeromorphicAt (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty]
    exact (MeromorphicAt.id _).inv.add (MeromorphicAt.id _)
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe]
    exact (MeromorphicAt.id _).add (MeromorphicAt.id _).inv

theorem meromorphicAt_gY (p : OnePoint ℂ) :
    MeromorphicAt (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  by_cases h : p = ∞
  · subst h
    rw [gY_comp_infty]
    exact ((MeromorphicAt.id _).inv.sub (MeromorphicAt.id _)).div (MeromorphicAt.const 2 _)
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gY_comp_coe]
    exact ((MeromorphicAt.id _).sub (MeromorphicAt.id _).inv).div (MeromorphicAt.const 2 _)

theorem analyticAt_gY {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ => (w - w⁻¹) / 2) z :=
  (analyticAt_id.sub (analyticAt_id.inv hz)).div analyticAt_const two_ne_zero

/-- `E_1MM` of the Gaussian model `V' = x`, `D = 1`, `D P = T = 1`: `y² - x²/4 + 1`. -/
theorem eval_gaussianOne (a b : ℂ) :
    MvPolynomial.eval ![a, b] (oneMatrixSpectralPolynomial Polynomial.X 1 (Polynomial.C 1)) =
      b ^ 2 - a ^ 2 / 4 + 1 :=
  eval_oneMatrixSpectralPolynomial_gaussian 1 a b

/-- Finite points of `ℂP¹` lie on `E_1MM = 0` (at `z = 0` and `∞`, `x` is not holomorphic). -/
theorem eval_E_gaussianOne (p : OnePoint ℂ)
    (hx : AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    MvPolynomial.eval ![gX p, gY p]
      (oneMatrixSpectralPolynomial Polynomial.X 1 (Polynomial.C 1)) = 0 := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty, extChartAt_infty_apply] at hx
    exact (not_analyticAt_inv_add hx).elim
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe, extChartAt_coe_apply] at hx
    by_cases ha : a = 0
    · subst ha
      exact (not_analyticAt_add_inv hx).elim
    · rw [eval_gaussianOne, gX_coe, gY_coe]
      linear_combination (-1 : ℂ) * mul_inv_cancel₀ ha

/-- Every point `(a, b)` of `y² = x²/4 - 1` is `(x, y)` of the finite point `z = (a + 2b)/2`. -/
theorem exists_eq_gaussianOne (a b : ℂ)
    (hab : MvPolynomial.eval ![a, b]
      (oneMatrixSpectralPolynomial Polynomial.X 1 (Polynomial.C 1)) = 0) :
    ∃ p : OnePoint ℂ, AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      AnalyticAt ℂ (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
        gX p = a ∧ gY p = b := by
  rw [eval_gaussianOne] at hab
  have hz : (a + 2 * b) / 2 ≠ 0 := fun h0 =>
    one_ne_zero (by linear_combination hab - (b - a / 2) * h0 : (1 : ℂ) = 0)
  have hinv : ((a + 2 * b) / 2)⁻¹ = (a - 2 * b) / 2 :=
    (eq_inv_of_mul_eq_one_left (by linear_combination -hab)).symm
  refine ⟨(((a + 2 * b) / 2 : ℂ) : OnePoint ℂ), ?_, ?_, ?_, ?_⟩
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact analyticAt_add_inv hz
  · rw [gY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_gY hz
  · rw [gX_coe, hinv]
    ring
  · rw [gY_coe, hinv]
    ring

/-- `z = (x + 2y)/2` on finite points. -/
theorem coe_eq_of_gXY (a : ℂ) : a = (gX (a : OnePoint ℂ) + 2 * gY (a : OnePoint ℂ)) / 2 := by
  rw [gX_coe, gY_coe]
  ring

/-- `(x, y)` is injective off `{∞}`. -/
theorem injOn_gXY : ∃ s : Set (OnePoint ℂ), s.Finite ∧ Set.InjOn (fun p => (gX p, gY p)) sᶜ := by
  refine ⟨{∞}, Set.finite_singleton _, fun p hp q hq hpq => ?_⟩
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
  obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq)
  simp only [Prod.mk.injEq] at hpq
  have h1 := coe_eq_of_gXY a
  rw [hpq.1, hpq.2, ← coe_eq_of_gXY b] at h1
  exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) h1

/-- The loop is closed. -/
theorem circ_cw_closed : ((circ cw 0 : ℂ) : OnePoint ℂ) = ((circ cw 1 : ℂ) : OnePoint ℂ) := by
  rw [circ_zero, circ_cw_one]

theorem analyticAt_gX_circ (t : ℝ) :
    AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ) ((circ cw t : ℂ) : OnePoint ℂ)) := by
  rw [gX_comp_coe, extChartAt_coe_apply]
  exact analyticAt_add_inv (circ_ne_zero cw t)

theorem analyticAt_gY_circ (t : ℝ) :
    AnalyticAt ℂ (gY ∘ (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ) ((circ cw t : ℂ) : OnePoint ℂ)) := by
  rw [gY_comp_coe, extChartAt_coe_apply]
  exact analyticAt_gY (circ_ne_zero cw t)

/-- `x ∘ A = e^{ct} + e^{-ct}` is `C¹`. -/
theorem contDiff_gX_circ : ContDiff ℝ 1 (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) :=
  (contDiff_circ cw).add ((contDiff_circ cw).inv (circ_ne_zero cw))

theorem deriv_gX_circ (t : ℝ) :
    deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t =
      cw * circ cw t - cw * (circ cw t)⁻¹ := by
  have h := (hasDerivAt_circ cw t).add (hasDerivAt_circ_inv cw t)
  rw [show (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) =
    fun t => circ cw t + (circ cw t)⁻¹ from rfl]
  exact (h.congr_deriv (by ring)).deriv

/-- `∮_A y dx = 2πi`: the integrand is `(c/2)(e^{2ct} - 2 + e^{-2ct})` with `c = -2πi`. -/
theorem integral_gY_deriv :
    ∫ t in (0 : ℝ)..1, gY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t = -cw := by
  have h : ∀ t : ℝ, gY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t =
        cw / 2 * circ cw t ^ 2 + -cw + cw / 2 * (circ cw t)⁻¹ ^ 2 := by
    intro t
    rw [deriv_gX_circ, gY_coe]
    linear_combination (-cw) * mul_inv_cancel₀ (circ_ne_zero cw t)
  rw [intervalIntegral.integral_congr fun t _ => h t]
  exact integral_circ_laurent cw_ne_zero exp_two_cw _ _ _

/-- `(2πi)⁻¹ ∮_A y dx = 1 = ε₁`. -/
theorem period_gaussianOne :
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, gY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t = 1 := by
  rw [integral_gY_deriv]
  exact inv_two_pi_I_mul_neg_cw

theorem norm_circ_cw (t : ℝ) : ‖circ cw t‖ = 1 := by
  rw [circ, show cw * (t : ℂ) = ((-(2 * π * t) : ℝ) : ℂ) * I by rw [cw]; push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem cut_mem_slitPlane (t : ℝ) : 1 - (circ cw t)⁻¹ ^ 2 / 4 ∈ Complex.slitPlane := by
  have h : ‖(circ cw t)⁻¹ ^ 2 / 4‖ < 1 := by
    rw [norm_div, norm_pow, norm_inv, norm_circ_cw]
    norm_num
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.sub_re, Complex.one_re]
  linarith [Complex.re_le_norm ((circ cw t)⁻¹ ^ 2 / 4)]

theorem exp_half_log_re_nonneg (w : ℂ) : 0 ≤ (cexp (Complex.log w / 2)).re := by
  have h : (Complex.log w / 2).im = Complex.arg w / 2 := by simp [Complex.log_im]
  rw [Complex.exp_re, h]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Complex.neg_pi_lt_arg w]) (by linarith [Complex.arg_le_pi w]))

/-- The root `s = √(1 - 4/x²)` along the circle `x = 4 e^{-2πit}`. -/
def cutRoot (t : ℝ) : ℂ := cexp (Complex.log (1 - (circ cw t)⁻¹ ^ 2 / 4) / 2)

theorem cutRoot_re_nonneg (t : ℝ) : 0 ≤ (cutRoot t).re := exp_half_log_re_nonneg _

theorem cutRoot_sq (t : ℝ) : cutRoot t ^ 2 = 1 - (circ cw t)⁻¹ ^ 2 / 4 := by
  rw [pow_two (cutRoot t), cutRoot, ← Complex.exp_add, add_halves,
    Complex.exp_log (Complex.slitPlane_ne_zero (cut_mem_slitPlane t))]

theorem cutRoot_one : cutRoot 1 = cutRoot 0 := by
  simp only [cutRoot, circ_zero, circ_cw_one]

theorem four_mul_cutRoot (t : ℝ) : 4 * circ cw t ^ 2 * (1 - cutRoot t ^ 2) = 1 := by
  have h := mul_inv_cancel₀ (circ_ne_zero cw t)
  rw [cutRoot_sq]
  linear_combination (circ cw t * (circ cw t)⁻¹ + 1) * h

theorem differentiableAt_cutRoot (t : ℝ) : DifferentiableAt ℝ cutRoot t := by
  have h : DifferentiableAt ℝ (fun s : ℝ => 1 - (circ cw s)⁻¹ ^ 2 / 4) t :=
    (((hasDerivAt_circ_inv cw t).differentiableAt.pow 2).div_const 4).const_sub 1
  exact ((h.hasDerivAt.clog_real (cut_mem_slitPlane t)).div_const 2).cexp.differentiableAt

theorem continuous_cutRoot : Continuous cutRoot :=
  continuous_iff_continuousAt.2 fun t => (differentiableAt_cutRoot t).continuousAt

theorem one_add_cutRoot_mem (t : ℝ) : 1 + cutRoot t ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [Complex.add_re, Complex.one_re]
  linarith [cutRoot_re_nonneg t]

/-- The loop `z = (x + √(x² - 4))/2` over the circle `x = 4 e^{-2πit}`, on the sheet `|z| > 1`. -/
def cutLoop (t : ℝ) : ℂ := 2 * circ cw t * (1 + cutRoot t)

theorem cutLoop_inv (t : ℝ) : (cutLoop t)⁻¹ = 2 * circ cw t * (1 - cutRoot t) :=
  inv_eq_of_mul_eq_one_right (by rw [cutLoop]; linear_combination four_mul_cutRoot t)

theorem cutLoop_add_inv (t : ℝ) : cutLoop t + (cutLoop t)⁻¹ = 4 * circ cw t := by
  rw [cutLoop_inv, cutLoop]
  ring

theorem one_lt_norm_cutLoop (t : ℝ) : 1 < ‖cutLoop t‖ := by
  have h := Complex.re_le_norm (1 + cutRoot t)
  rw [Complex.add_re, Complex.one_re] at h
  have h0 := cutRoot_re_nonneg t
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [cutLoop, norm_mul, norm_mul, norm_circ_cw, h2]
  linarith

theorem cutLoop_ne_zero (t : ℝ) : cutLoop t ≠ 0 :=
  norm_pos_iff.1 (zero_lt_one.trans (one_lt_norm_cutLoop t))

theorem norm_cutLoop_inv_lt (t : ℝ) : ‖(cutLoop t)⁻¹‖ < ‖cutLoop t‖ := by
  rw [norm_inv]
  exact (inv_lt_one_of_one_lt₀ (one_lt_norm_cutLoop t)).trans (one_lt_norm_cutLoop t)

theorem continuous_cutLoop : Continuous cutLoop :=
  (continuous_const.mul (continuous_circ cw)).mul (continuous_const.add continuous_cutRoot)

/-- The loop is closed. -/
theorem cutLoop_closed : ((cutLoop 0 : ℂ) : OnePoint ℂ) = ((cutLoop 1 : ℂ) : OnePoint ℂ) := by
  rw [cutLoop, cutLoop, circ_zero, circ_cw_one, cutRoot_one]

theorem intervalIntegrable_cutLoop_inv :
    IntervalIntegrable (fun t => (cutLoop t)⁻¹ * (4 * (cw * circ cw t)))
      MeasureTheory.volume 0 1 :=
  ((continuous_cutLoop.inv₀ cutLoop_ne_zero).mul
    (continuous_const.mul (continuous_const.mul (continuous_circ cw)))).intervalIntegrable 0 1

/-- `∮ z⁻¹ dx = -2πi`: a primitive is `log z + z⁻²/2`. -/
theorem integral_cutLoop_inv :
    ∫ t in (0 : ℝ)..1, (cutLoop t)⁻¹ * (4 * (cw * circ cw t)) = cw := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => cw * (s : ℂ) + Complex.log (1 + cutRoot s) +
        2 * ((circ cw s * (1 - cutRoot s)) * (circ cw s * (1 - cutRoot s))))
      ((cutLoop t)⁻¹ * (4 * (cw * circ cw t))) t := by
    intro t _
    have hs := (differentiableAt_cutRoot t).hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => cw * (s : ℂ)) cw t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.const_mul cw)
    have h2 : HasDerivAt (fun s : ℝ => Complex.log (1 + cutRoot s))
        (deriv cutRoot t / (1 + cutRoot t)) t :=
      (hs.const_add 1).clog_real (one_add_cutRoot_mem t)
    have h3 : HasDerivAt (fun s : ℝ => circ cw s * (1 - cutRoot s))
        (cw * circ cw t * (1 - cutRoot t) + circ cw t * -deriv cutRoot t) t :=
      (hasDerivAt_circ cw t).mul (hs.const_sub 1)
    have h4 : HasDerivAt
        (fun s : ℝ => (circ cw s * (1 - cutRoot s)) * (circ cw s * (1 - cutRoot s)))
        ((cw * circ cw t * (1 - cutRoot t) + circ cw t * -deriv cutRoot t) *
            (circ cw t * (1 - cutRoot t)) +
          (circ cw t * (1 - cutRoot t)) *
            (cw * circ cw t * (1 - cutRoot t) + circ cw t * -deriv cutRoot t)) t :=
      h3.mul h3
    refine ((h1.add h2).add (h4.const_mul 2)).congr_deriv ?_
    have hq := four_mul_cutRoot t
    have hi : (1 + cutRoot t)⁻¹ = 4 * circ cw t ^ 2 * (1 - cutRoot t) :=
      inv_eq_of_mul_eq_one_right (by linear_combination hq)
    rw [cutLoop_inv, div_eq_mul_inv, hi]
    linear_combination (-cw) * hq
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt h
    intervalIntegrable_cutLoop_inv).trans ?_
  simp only [circ_zero, circ_cw_one, cutRoot_one, ofReal_one, ofReal_zero]
  ring

/-- `∮ (κ x - z⁻¹) dx = 2πi`. -/
theorem integral_cutLoop (κ : ℂ) :
    ∫ t in (0 : ℝ)..1, (κ * (4 * circ cw t) - (cutLoop t)⁻¹) * (4 * (cw * circ cw t)) = -cw := by
  have h : ∀ t : ℝ, (κ * (4 * circ cw t) - (cutLoop t)⁻¹) * (4 * (cw * circ cw t)) =
      16 * κ * cw * circ cw t ^ 2 - (cutLoop t)⁻¹ * (4 * (cw * circ cw t)) := fun t => by ring
  have h1 : IntervalIntegrable (fun t => 16 * κ * cw * circ cw t ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_const.mul ((continuous_circ cw).pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr fun t _ => h t,
    intervalIntegral.integral_sub h1 intervalIntegrable_cutLoop_inv,
    intervalIntegral.integral_const_mul, integral_circ_sq cw_ne_zero exp_two_cw,
    integral_cutLoop_inv, mul_zero, zero_sub]

theorem gX_cutLoop (t : ℝ) : gX ((cutLoop t : ℂ) : OnePoint ℂ) = 4 * circ cw t :=
  cutLoop_add_inv t

theorem gY_cutLoop (t : ℝ) :
    gY ((cutLoop t : ℂ) : OnePoint ℂ) = 1 / 2 * (4 * circ cw t) - (cutLoop t)⁻¹ := by
  rw [gY_coe]
  linear_combination (1 / 2 : ℂ) * cutLoop_add_inv t

/-- Along the loop, `x` runs once round the circle `|x| = 4`, clockwise. -/
theorem gX_cutLoop_eq (t : ℝ) :
    gX ((cutLoop t : ℂ) : OnePoint ℂ) = 0 + ((4 : ℝ) : ℂ) * cexp (-(2 * π * I * t)) := by
  rw [zero_add, Complex.ofReal_ofNat, gX_cutLoop, circ, cw, neg_mul]

theorem deriv_gX_cutLoop (t : ℝ) :
    deriv (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) t = 4 * (cw * circ cw t) := by
  rw [show (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) = fun t => 4 * circ cw t from
    funext fun t => gX_cutLoop t]
  exact ((hasDerivAt_circ cw t).const_mul 4).deriv

theorem analyticAt_gX_cutLoop (t : ℝ) :
    AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)) := by
  rw [gX_comp_coe, extChartAt_coe_apply]
  exact analyticAt_add_inv (cutLoop_ne_zero t)

theorem analyticAt_gY_cutLoop (t : ℝ) :
    AnalyticAt ℂ (gY ∘ (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)) := by
  rw [gY_comp_coe, extChartAt_coe_apply]
  exact analyticAt_gY (cutLoop_ne_zero t)

/-- Along the loop, `y` is nearer to `x/2` than to `-x/2`. -/
theorem norm_gY_cutLoop_lt (t : ℝ) :
    ‖gY ((cutLoop t : ℂ) : OnePoint ℂ) - gX ((cutLoop t : ℂ) : OnePoint ℂ) / 2‖ <
      ‖gY ((cutLoop t : ℂ) : OnePoint ℂ) + gX ((cutLoop t : ℂ) : OnePoint ℂ) / 2‖ := by
  have h1 : gY ((cutLoop t : ℂ) : OnePoint ℂ) - gX ((cutLoop t : ℂ) : OnePoint ℂ) / 2 =
      -(cutLoop t)⁻¹ := by
    rw [gY_coe, gX_coe]
    ring
  have h2 : gY ((cutLoop t : ℂ) : OnePoint ℂ) + gX ((cutLoop t : ℂ) : OnePoint ℂ) / 2 =
      cutLoop t := by
    rw [gY_coe, gX_coe]
    ring
  rw [h1, h2, norm_neg]
  exact norm_cutLoop_inv_lt t

/-- `(2πi)⁻¹ ∮_A y dx = 1 = ε₁` along the loop over `|x| = 4`. -/
theorem period_gaussianOne_cutLoop :
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, gY ((cutLoop t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) t = 1 := by
  have h : ∀ t : ℝ, gY ((cutLoop t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) t =
        (1 / 2 * (4 * circ cw t) - (cutLoop t)⁻¹) * (4 * (cw * circ cw t)) := fun t => by
    rw [gY_cutLoop, deriv_gX_cutLoop]
  rw [intervalIntegral.integral_congr fun t _ => h t, integral_cutLoop]
  exact inv_two_pi_I_mul_neg_cw

/-- The classical spectral curve of the Gaussian one-matrix model `V' = x`
(`numer = X`, `D = 1`), `d = 1` saddle at `X₁ = 0`, `D P = T = 1`, filling fraction `ε₁ = 1`:
`E_1MM = y² - x²/4 + 1`, the genus-zero curve `y² = x²/4 - 1` realised on `ℂP¹` by
`x = z + 1/z`, `y = (z - 1/z)/2` (poles at `0` and `∞`, both meromorphic), birational onto
`E_1MM = 0` (`z = (x + 2y)/2`), with the `A`-cycle the unit circle run clockwise, along which
`(2πi)⁻¹ ∮ y dx = 1`. Non-degenerate: an irreducible conic, degree `2` in `y` and in `x`.

See more: Eynard–Orantin §10.1.2, Eqs. (10-10)–(10-12), printed p. 49, the one-cut Gaussian
curve. -/
def gaussianOneMatrixCurve : OneMatrixSpectralCurve (OnePoint ℂ) where
  numer := Polynomial.X
  denom := 1
  denom_ne_zero := one_ne_zero
  d := 1
  saddle := fun _ => 0
  numer_eq := by simp
  filling := fun _ => 1
  Q := Polynomial.C 1
  degree_Q_lt := by simp
  x := gX
  y := gY
  meromorphicAt_x := meromorphicAt_gX
  meromorphicAt_y := meromorphicAt_gY
  eval_E := fun p hx _ => eval_E_gaussianOne p hx
  exists_eq := exists_eq_gaussianOne
  exists_finite_injOn := injOn_gXY
  radius := fun _ => 4
  radius_pos := fun _ => (by norm_num : (0 : ℝ) < 4)
  radius_add_lt := fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  denom_eval_ne_zero := fun _ _ _ => by simp
  cycle := fun _ t => ((cutLoop t : ℂ) : OnePoint ℂ)
  continuous_cycle := fun _ => continuous_coe.comp continuous_cutLoop
  cycle_zero := fun _ => cutLoop_closed
  analyticAt_x_cycle := fun _ t _ => analyticAt_gX_cutLoop t
  analyticAt_y_cycle := fun _ t _ => analyticAt_gY_cutLoop t
  x_cycle := fun _ t _ => gX_cutLoop_eq t
  norm_y_cycle_lt := fun _ t _ => by
    simpa only [Polynomial.eval_X, Polynomial.eval_one, div_one] using norm_gY_cutLoop_lt t
  period_cycle := fun _ => period_gaussianOne_cutLoop

/-- The curve has one saddle, at `X₁ = 0`, with filling fraction `1`. -/
theorem gaussianOneMatrixCurve_d : gaussianOneMatrixCurve.d = 1 := rfl

theorem gaussianOneMatrixCurve_x : gaussianOneMatrixCurve.x = gX := rfl

theorem gaussianOneMatrixCurve_y : gaussianOneMatrixCurve.y = gY := rfl

/-- At the finite point `z = 2`, `x = 5/2`, `y = 3/4`, and `y² = x²/4 - 1`. -/
theorem gXY_two : gX ((2 : ℂ) : OnePoint ℂ) = 5 / 2 ∧ gY ((2 : ℂ) : OnePoint ℂ) = 3 / 4 := by
  constructor <;> norm_num

theorem ratTaylorCoeff_one_zero' (p : Polynomial ℂ) (j : ℕ) :
    ratTaylorCoeff p 1 0 j = p.coeff j := by
  simp [ratTaylorCoeff, Polynomial.coe_one, Polynomial.coeff_coe]

/-- The Gaussian two-matrix model `V₁ = x²`, `V₂ = y²/2` (so `V₁' = 2x`, `V₂' = y`), expanded
around its single saddle point `(0, 0)` (`V₁''V₂'' = 2 ≠ 1`), with `n₁ = n = 1`. -/
def gaussianTwo : TwoMatrixModel where
  numer₁ := Polynomial.C 2 * Polynomial.X
  denom₁ := 1
  numer₂ := Polynomial.X
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 1
  saddleX := fun _ => 0
  saddleY := fun _ => 0
  saddle_injective := fun i j _ => Fin.ext (by omega)
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun _ => by simp
  saddle₂ := fun _ => by simp
  nondegenerate := fun _ => by
    rw [ratTaylorCoeff_one_zero', ratTaylorCoeff_one_zero']
    norm_num [Polynomial.coeff_C_mul_X]
  filling := fun _ => 1

theorem size_gaussianTwo : gaussianTwo.size = 1 := by
  show ∑ _i : Fin 1, (1 : ℕ) = 1
  simp

theorem filling_gaussianTwo (i : Fin gaussianTwo.d) : gaussianTwo.filling i = 1 := rfl

/-- `E_2MM` at `T = 1`, `D₁ D₂ P = 2`: `(2x - y)(y - x) - 1`. -/
theorem eval_gaussianTwo (a b : ℂ) :
    MvPolynomial.eval ![a, b] (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1) =
      (2 * a - b) * (b - a) - 1 := by
  simp only [TwoMatrixModel.classicalSpectralPolynomial, gaussianTwo, map_sub, map_mul, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X, eval_aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- `y = 2z + 1/z`, so that `(2x - y)(y - x) = (1/z) z = 1`. -/
def hY : OnePoint ℂ → ℂ := ext fun z => 2 * z + z⁻¹

@[simp] theorem hY_coe (z : ℂ) : hY (z : OnePoint ℂ) = 2 * z + z⁻¹ := rfl

theorem hY_comp_coe (a : ℂ) :
    hY ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = fun z : ℂ => 2 * z + z⁻¹ :=
  ext_comp_extChartAt_symm_coe _ a

theorem hY_comp_infty :
    hY ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => 2 * w⁻¹ + w := by
  rw [hY, ext_comp_extChartAt_symm_infty (fun z : ℂ => 2 * z + z⁻¹) (by simp)]
  simp only [inv_inv]

theorem meromorphicAt_hY (p : OnePoint ℂ) :
    MeromorphicAt (hY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  by_cases h : p = ∞
  · subst h
    rw [hY_comp_infty]
    exact ((MeromorphicAt.const 2 _).mul (MeromorphicAt.id _).inv).add (MeromorphicAt.id _)
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [hY_comp_coe]
    exact ((MeromorphicAt.const 2 _).mul (MeromorphicAt.id _)).add (MeromorphicAt.id _).inv

theorem analyticAt_hY {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ (fun w : ℂ => 2 * w + w⁻¹) z :=
  (analyticAt_const.mul analyticAt_id).add (analyticAt_id.inv hz)

/-- Finite points of `ℂP¹` lie on `E_2MM = 0` (at `z = 0` and `∞`, `x` is not holomorphic). -/
theorem eval_E_gaussianTwo (p : OnePoint ℂ)
    (hx : AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    MvPolynomial.eval ![gX p, hY p]
      (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1) = 0 := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty, extChartAt_infty_apply] at hx
    exact (not_analyticAt_inv_add hx).elim
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe, extChartAt_coe_apply] at hx
    by_cases ha : a = 0
    · subst ha
      exact (not_analyticAt_add_inv hx).elim
    · rw [eval_gaussianTwo, gX_coe, hY_coe]
      linear_combination mul_inv_cancel₀ ha

/-- Every point `(a, b)` of `(2x - y)(y - x) = 1` is `(x, y)` of the finite point `z = b - a`. -/
theorem exists_eq_gaussianTwo (a b : ℂ)
    (hab : MvPolynomial.eval ![a, b]
      (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1) = 0) :
    ∃ p : OnePoint ℂ, AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      AnalyticAt ℂ (hY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
        gX p = a ∧ hY p = b := by
  rw [eval_gaussianTwo] at hab
  have hz : b - a ≠ 0 := fun h0 =>
    one_ne_zero (by linear_combination -hab + (2 * a - b) * h0 : (1 : ℂ) = 0)
  have hinv : (b - a)⁻¹ = 2 * a - b :=
    (eq_inv_of_mul_eq_one_left (by linear_combination hab)).symm
  refine ⟨((b - a : ℂ) : OnePoint ℂ), ?_, ?_, ?_, ?_⟩
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact analyticAt_add_inv hz
  · rw [hY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_hY hz
  · rw [gX_coe, hinv]
    ring
  · rw [hY_coe, hinv]
    ring

/-- `z = y - x` on finite points. -/
theorem coe_eq_of_gX_hY (a : ℂ) : a = hY (a : OnePoint ℂ) - gX (a : OnePoint ℂ) := by
  rw [gX_coe, hY_coe]
  ring

/-- `(x, y)` is injective off `{∞}`. -/
theorem injOn_gX_hY :
    ∃ s : Set (OnePoint ℂ), s.Finite ∧ Set.InjOn (fun p => (gX p, hY p)) sᶜ := by
  refine ⟨{∞}, Set.finite_singleton _, fun p hp q hq hpq => ?_⟩
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
  obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq)
  simp only [Prod.mk.injEq] at hpq
  have h1 := coe_eq_of_gX_hY a
  rw [hpq.1, hpq.2, ← coe_eq_of_gX_hY b] at h1
  exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) h1

theorem analyticAt_hY_circ (t : ℝ) :
    AnalyticAt ℂ (hY ∘ (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((circ cw t : ℂ) : OnePoint ℂ) ((circ cw t : ℂ) : OnePoint ℂ)) := by
  rw [hY_comp_coe, extChartAt_coe_apply]
  exact analyticAt_hY (circ_ne_zero cw t)

/-- `∮_A y dx = 2πi`: the integrand is `c(2e^{2ct} - 1 - e^{-2ct})` with `c = -2πi`. -/
theorem integral_hY_deriv :
    ∫ t in (0 : ℝ)..1, hY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t = -cw := by
  have h : ∀ t : ℝ, hY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t =
        2 * cw * circ cw t ^ 2 + -cw + -cw * (circ cw t)⁻¹ ^ 2 := by
    intro t
    rw [deriv_gX_circ, hY_coe]
    linear_combination (-cw) * mul_inv_cancel₀ (circ_ne_zero cw t)
  rw [intervalIntegral.integral_congr fun t _ => h t]
  exact integral_circ_laurent cw_ne_zero exp_two_cw _ _ _

/-- `(2πi)⁻¹ ∮_A y dx = 1 = T n₁/n`. -/
theorem period_gaussianTwo (i : Fin gaussianTwo.d) :
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, hY ((circ cw t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((circ cw t : ℂ) : OnePoint ℂ)) t =
        1 * (gaussianTwo.filling i : ℂ) / (gaussianTwo.size : ℂ) := by
  rw [integral_hY_deriv, filling_gaussianTwo, size_gaussianTwo, Nat.cast_one, mul_one, div_one]
  exact inv_two_pi_I_mul_neg_cw

theorem analyticAt_hY_cutLoop (t : ℝ) :
    AnalyticAt ℂ (hY ∘ (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)).symm)
      (extChartAt 𝓘(ℂ) ((cutLoop t : ℂ) : OnePoint ℂ) ((cutLoop t : ℂ) : OnePoint ℂ)) := by
  rw [hY_comp_coe, extChartAt_coe_apply]
  exact analyticAt_hY (cutLoop_ne_zero t)

theorem hY_cutLoop (t : ℝ) :
    hY ((cutLoop t : ℂ) : OnePoint ℂ) = 2 * (4 * circ cw t) - (cutLoop t)⁻¹ := by
  rw [hY_coe]
  linear_combination (2 : ℂ) * cutLoop_add_inv t

/-- `(2πi)⁻¹ ∮_A y dx = 1 = T n₁/n` along the loop over `|x| = 4`. -/
theorem period_gaussianTwo_cutLoop (i : Fin gaussianTwo.d) :
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, hY ((cutLoop t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) t =
        1 * (gaussianTwo.filling i : ℂ) / (gaussianTwo.size : ℂ) := by
  have h : ∀ t : ℝ, hY ((cutLoop t : ℂ) : OnePoint ℂ) *
      deriv (gX ∘ fun t : ℝ => ((cutLoop t : ℂ) : OnePoint ℂ)) t =
        (2 * (4 * circ cw t) - (cutLoop t)⁻¹) * (4 * (cw * circ cw t)) := fun t => by
    rw [hY_cutLoop, deriv_gX_cutLoop]
  rw [intervalIntegral.integral_congr fun t _ => h t, integral_cutLoop, filling_gaussianTwo,
    size_gaussianTwo, Nat.cast_one, mul_one, div_one]
  exact inv_two_pi_I_mul_neg_cw

theorem classicalSpectralPolynomial_gaussianTwo :
    gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1 =
      (MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.X 1) *
        (MvPolynomial.X 1 - MvPolynomial.X 0) - MvPolynomial.C 1 :=
  MvPolynomial.funext fun v => by
    have hv : v = ![v 0, v 1] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [hv, eval_gaussianTwo]
    simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]

/-- `∂E_2MM/∂y = 3x - 2y`. -/
theorem eval_pderiv_gaussianTwo (a b : ℂ) :
    MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1
      (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1)) = 3 * a - 2 * b := by
  have h : MvPolynomial.pderiv 1 (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) = 0 :=
    MvPolynomial.pderiv_X_of_ne (by decide)
  rw [classicalSpectralPolynomial_gaussianTwo]
  simp only [map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self,
    MvPolynomial.pderiv_one,
    h, map_add, map_mul, map_zero, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem pderiv_cutLoop_ne_zero (t : ℝ) :
    MvPolynomial.eval ![gX ((cutLoop t : ℂ) : OnePoint ℂ), hY ((cutLoop t : ℂ) : OnePoint ℂ)]
      (MvPolynomial.pderiv 1
        (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1)) ≠ 0 := by
  have h : 3 * gX ((cutLoop t : ℂ) : OnePoint ℂ) - 2 * hY ((cutLoop t : ℂ) : OnePoint ℂ) =
      (cutLoop t)⁻¹ - cutLoop t := by
    rw [gX_coe, hY_coe]
    ring
  rw [eval_pderiv_gaussianTwo, h]
  exact sub_ne_zero.2 fun h => (norm_cutLoop_inv_lt t).ne (congrArg norm h)

/-- Along the loop, `y` is nearer to `V₁' = 2x` than the other root `b` of `E_2MM(x, b) = 0`. -/
theorem norm_hY_cutLoop_lt (t : ℝ) {b : ℂ}
    (hb : MvPolynomial.eval ![gX ((cutLoop t : ℂ) : OnePoint ℂ), b]
      (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C 2) 1) = 0)
    (hne : b ≠ hY ((cutLoop t : ℂ) : OnePoint ℂ)) :
    ‖hY ((cutLoop t : ℂ) : OnePoint ℂ) - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ)‖ <
      ‖b - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ)‖ := by
  rw [eval_gaussianTwo, gX_coe] at hb
  rw [hY_coe] at hne
  have h : (b - (2 * cutLoop t + (cutLoop t)⁻¹)) * (b - (cutLoop t + 2 * (cutLoop t)⁻¹)) = 0 := by
    linear_combination (-1 : ℂ) * hb + mul_inv_cancel₀ (cutLoop_ne_zero t)
  have hb' : b = cutLoop t + 2 * (cutLoop t)⁻¹ :=
    sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne))
  have h1 : hY ((cutLoop t : ℂ) : OnePoint ℂ) - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ) =
      -(cutLoop t)⁻¹ := by
    rw [hY_coe, gX_coe]
    ring
  have h2 : b - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ) = -cutLoop t := by
    rw [hb', gX_coe]
    ring
  rw [h1, h2, norm_neg, norm_neg]
  exact norm_cutLoop_inv_lt t

theorem eq_zero_of_mem_support_C {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (MvPolynomial.C 2 : MvPolynomial (Fin 2) ℂ).support) : s = 0 := by
  by_contra h
  exact MvPolynomial.mem_support_iff.1 hs
    (by rw [MvPolynomial.coeff_C, if_neg fun h0 => h h0.symm])

theorem natDegree_numer₁_gaussianTwo : gaussianTwo.numer₁.natDegree = 1 :=
  Polynomial.natDegree_C_mul_X 2 two_ne_zero

theorem natDegree_numer₂_gaussianTwo : gaussianTwo.numer₂.natDegree = 1 :=
  Polynomial.natDegree_X

/-- The classical spectral curve of the Gaussian two-matrix model `gaussianTwo`
(`V₁' = 2x`, `V₂' = y`, one saddle `(0, 0)`, `n₁ = n = 1`) at `T = 1`, with `D₁ D₂ P = 2`:
`E_2MM = (2x - y)(y - x) - 2 + 1`, the smooth conic `-2x² + 3xy - y² - 1 = 0` realised on
`ℂP¹` by `x = z + 1/z`, `y = 2z + 1/z` (`2x - y = 1/z`, `y - x = z`), birational onto
`E_2MM = 0` (`z = y - x`), with the `A`-cycle the unit circle run clockwise, along which
`(2πi)⁻¹ ∮ y dx = 1 = T n₁/n`. Non-degenerate: an irreducible conic of degree `2` in `x` and
in `y`; `P ≠ 0`.

See more: Eynard–Orantin Eqs. (10-25)–(10-27), printed p. 51, the Gaussian two-matrix curve. -/
def gaussianTwoMatrixCurve : gaussianTwo.ClassicalSpectralCurve 1 (OnePoint ℂ) where
  exists_saddle_eq := by
    intros
    refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    simp [show gaussianTwo.numer₁ = Polynomial.C 2 * Polynomial.X from rfl,
      show gaussianTwo.denom₁ = 1 from rfl, show gaussianTwo.numer₂ = Polynomial.X from rfl,
      show gaussianTwo.denom₂ = 1 from rfl,
      show ∀ i, gaussianTwo.saddleX i = 0 from fun _ => rfl,
      show ∀ i, gaussianTwo.saddleY i = 0 from fun _ => rfl] at * <;>
    first | grind | (subst_vars; simp_all)
  R := MvPolynomial.C 2
  lt_of_mem_support_zero := fun s hs => by
    rw [eq_zero_of_mem_support_C hs]
    simp [natDegree_numer₁_gaussianTwo]
  lt_of_mem_support_one := fun s hs => by
    rw [eq_zero_of_mem_support_C hs]
    simp [natDegree_numer₂_gaussianTwo]
  x := gX
  y := hY
  meromorphicAt_x := meromorphicAt_gX
  meromorphicAt_y := meromorphicAt_hY
  eval_E := fun p hx _ => eval_E_gaussianTwo p hx
  exists_eq := exists_eq_gaussianTwo
  exists_finite_injOn := injOn_gX_hY
  radius := fun _ => 4
  radius_pos := fun _ => (by norm_num : (0 : ℝ) < 4)
  radius_add_lt := fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij
  denom_eval_ne_zero := fun _ _ _ => by simp [gaussianTwo]
  cycle := fun _ t => ((cutLoop t : ℂ) : OnePoint ℂ)
  continuous_cycle := fun _ => continuous_coe.comp continuous_cutLoop
  cycle_zero := fun _ => cutLoop_closed
  analyticAt_x_cycle := fun _ t _ => analyticAt_gX_cutLoop t
  analyticAt_y_cycle := fun _ t _ => analyticAt_hY_cutLoop t
  x_cycle := fun _ t _ => gX_cutLoop_eq t
  pderiv_cycle_ne_zero := fun _ t _ => pderiv_cutLoop_ne_zero t
  norm_y_cycle_sub_lt := fun _ t _ b h1 h2 => by
    have h : ‖hY ((cutLoop t : ℂ) : OnePoint ℂ) - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ)‖ <
        ‖b - 2 * gX ((cutLoop t : ℂ) : OnePoint ℂ)‖ := by
      first
        | exact norm_hY_cutLoop_lt t h1 h2
        | exact norm_hY_cutLoop_lt t h2 h1
        | exact norm_hY_cutLoop_lt t h1 h2.symm
        | exact norm_hY_cutLoop_lt t h2 h1.symm
    simpa only [gaussianTwo, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, div_one] using h
  period_cycle := period_gaussianTwo_cutLoop

theorem gaussianTwoMatrixCurve_x : gaussianTwoMatrixCurve.x = gX := rfl

theorem gaussianTwoMatrixCurve_y : gaussianTwoMatrixCurve.y = hY := rfl

/-- At the finite point `z = 1`, `(x, y) = (2, 3)` and `(2x - y)(y - x) = 1`. -/
theorem gX_hY_one : gX ((1 : ℂ) : OnePoint ℂ) = 2 ∧ hY ((1 : ℂ) : OnePoint ℂ) = 3 := by
  constructor <;> norm_num

end QT.Witnesses.Analysis.Complex.TopologicalRecursion.SpectralCurve
