import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel
import Canon.Analysis.Complex.TopologicalRecursion.BergmanKernel.Sanity
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section

open Complex Filter Topology Manifold OnePoint TopologicalRecursion

namespace QT.Witnesses.Analysis.Complex.TopologicalRecursion.BergmanKernel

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
example : ConnectedSpace (OnePoint ℂ) := inferInstance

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

theorem analyticAt_sub_inv_div {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => (w - w⁻¹) / 2) z :=
  (analyticAt_id.sub (analyticAt_id.inv hz)).div analyticAt_const two_ne_zero

/-- `d(z + 1/z) = (1 - z⁻²) dz`. -/
theorem hasDerivAt_add_inv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w + w⁻¹) (1 - (z ^ 2)⁻¹) z :=
  ((hasDerivAt_id z).add (hasDerivAt_inv hz)).congr_deriv (by ring)

/-- `d((z - 1/z)/2) = (1 + z⁻²)/2 dz`. -/
theorem hasDerivAt_sub_inv_div {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => (w - w⁻¹) / 2) ((1 + (z ^ 2)⁻¹) / 2) z :=
  (((hasDerivAt_id z).sub (hasDerivAt_inv hz)).div_const 2).congr_deriv (by ring)

/-- `d²(z + 1/z)/dz² = 2/z³ ≠ 0` off `0`: the zeros `±1` of `dx` are simple. -/
theorem deriv_deriv_add_inv_ne_zero {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv fun w : ℂ => w + w⁻¹) z ≠ 0 := by
  have h1 : (deriv fun w : ℂ => w + w⁻¹) =ᶠ[𝓝 z] fun w => 1 - (w ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact (hasDerivAt_add_inv hw).deriv
  have h2 : HasDerivAt (fun w : ℂ => 1 - (w ^ 2)⁻¹) _ z :=
    ((hasDerivAt_inv (pow_ne_zero 2 hz)).comp z (hasDerivAt_pow 2 z)).const_sub 1
  rw [h1.deriv_eq, h2.deriv]
  simp [hz]

/-- `x = z + 1/z`: poles of order one at `0` and `∞`, the two sheets over `x = ∞`. -/
def gX : OnePoint ℂ → ℂ := ext fun z => z + z⁻¹

/-- `y = (z - 1/z)/2`, so that `y² = x²/4 - 1`. -/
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
  simp

theorem gY_comp_infty :
    gY ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => (w⁻¹ - w) / 2 := by
  rw [gY, ext_comp_extChartAt_symm_infty (fun z : ℂ => (z - z⁻¹) / 2) (by simp)]
  simp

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

/-- `x` is holomorphic (in its chart) exactly at the finite points `z ≠ 0`. -/
theorem analyticAt_gX_chart_iff (p : OnePoint ℂ) :
    AnalyticAt ℂ (gX ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ↔
      ∃ a : ℂ, a ≠ 0 ∧ (a : OnePoint ℂ) = p := by
  by_cases h : p = ∞
  · subst h
    rw [gX_comp_infty, extChartAt_infty_apply]
    exact ⟨fun hx => (not_analyticAt_inv_add hx).elim, fun ⟨a, _, ha⟩ => (coe_ne_infty a ha).elim⟩
  · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
    rw [gX_comp_coe, extChartAt_coe_apply]
    constructor
    · intro hx
      refine ⟨a, fun ha => ?_, rfl⟩
      subst ha
      exact not_analyticAt_add_inv hx
    · rintro ⟨b, hb, hba⟩
      rw [coe_eq_coe] at hba
      subst hba
      exact analyticAt_add_inv hb

/-- The branch points of `x = z + 1/z` on `ℂP¹` are exactly `z = 1` and `z = -1`; the poles `0`,
`∞` are not branch points. -/
theorem isBranchPoint_gX_iff (p : OnePoint ℂ) :
    IsBranchPoint gX p ↔ p = ((1 : ℂ) : OnePoint ℂ) ∨ p = ((-1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hx
    rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv ha).deriv] at hd
    have h2 : a * a = 1 := by
      have h' : (a ^ 2)⁻¹ = 1 := by linear_combination -hd
      rw [inv_eq_one] at h'
      rwa [← sq]
    rcases mul_self_eq_one_iff.1 h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨?_, ?_⟩
      · rw [gX_comp_coe, extChartAt_coe_apply]
        exact analyticAt_add_inv one_ne_zero
      · rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv one_ne_zero).deriv]
        norm_num
    · refine ⟨?_, ?_⟩
      · rw [gX_comp_coe, extChartAt_coe_apply]
        exact analyticAt_add_inv (by norm_num)
      · rw [gX_comp_coe, extChartAt_coe_apply, (hasDerivAt_add_inv (by norm_num)).deriv]
        norm_num

/-- The zeros of `dx` are simple: `d²x/dz² = 2/z³ = ±2` at `z = ±1`. -/
theorem simple_branchPoint_gX (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    deriv (deriv (gX ∘ (extChartAt 𝓘(ℂ) p).symm)) (extChartAt 𝓘(ℂ) p p) ≠ 0 := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact deriv_deriv_add_inv_ne_zero one_ne_zero
  · rw [gX_comp_coe, extChartAt_coe_apply]
    exact deriv_deriv_add_inv_ne_zero (by norm_num)

/-- `y` is holomorphic at the branch points. -/
theorem analyticAt_gY_of_isBranchPoint (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    AnalyticAt ℂ (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_sub_inv_div one_ne_zero
  · rw [gY_comp_coe, extChartAt_coe_apply]
    exact analyticAt_sub_inv_div (by norm_num)

/-- `dy = (1 + z⁻²)/2 dz = dz ≠ 0` at `z = ±1`: `y` is a square root of `x ∓ 2` there. -/
theorem deriv_gY_ne_zero_of_isBranchPoint (p : OnePoint ℂ) (hp : IsBranchPoint gX p) :
    deriv (gY ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ≠ 0 := by
  rcases (isBranchPoint_gX_iff p).1 hp with rfl | rfl
  · rw [gY_comp_coe, extChartAt_coe_apply, (hasDerivAt_sub_inv_div one_ne_zero).deriv]
    norm_num
  · rw [gY_comp_coe, extChartAt_coe_apply, (hasDerivAt_sub_inv_div (by norm_num)).deriv]
    norm_num

/-- `z = x/2 + y` on finite points: `(x, y)` is injective off `{0, ∞}`. -/
theorem injOn_gXY :
    ∃ s : Set (OnePoint ℂ), s.Finite ∧ Set.InjOn (fun p => (gX p, gY p)) sᶜ := by
  refine ⟨{∞, ((0 : ℂ) : OnePoint ℂ)}, (Set.finite_singleton _).insert _, fun p hp q hq hpq => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp hq
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hp.1
  obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 hq.1
  simp only [Prod.mk.injEq, gX_coe, gY_coe] at hpq
  rw [coe_eq_coe]
  linear_combination hpq.1 / 2 + hpq.2

/-- The constant term `-4y² - 4 ∈ ℂ[y]` of `E` as a polynomial in `x`. -/
def gaussQ : Polynomial ℂ := Polynomial.C (-4) * Polynomial.X ^ 2 + Polynomial.C (-4)

/-- `E` read in `ℂ[y][x]`: `x² + (-4y² - 4)`. -/
def gaussPoly : Polynomial (Polynomial ℂ) := Polynomial.X ^ 2 + Polynomial.C gaussQ

/-- `E` read in `(ℂ[y])[x]` with `ℂ[y]` as `MvPolynomial (Fin 1) ℂ`. -/
def gaussPoly' : Polynomial (MvPolynomial (Fin 1) ℂ) :=
  Polynomial.X ^ 2 + Polynomial.C (MvPolynomial.C (-4) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (-4))

/-- The polynomial `E(x, y) = x² - 4y² - 4` of the Gaussian curve, with `x` the variable `0` and
`y` the variable `1`. -/
def gaussE : MvPolynomial (Fin 2) ℂ := (MvPolynomial.finSuccEquiv ℂ 1).symm gaussPoly'

/-- `ℂ[y] ≅ MvPolynomial (Fin 1) ℂ`. -/
def oneVarEquiv : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  (MvPolynomial.finSuccEquiv ℂ 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)))

theorem oneVarEquiv_X : oneVarEquiv (MvPolynomial.X 0) = Polynomial.X := by
  simp [oneVarEquiv, MvPolynomial.finSuccEquiv_X_zero]

theorem oneVarEquiv_C (c : ℂ) : oneVarEquiv (MvPolynomial.C c) = Polynomial.C c := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]

theorem mapAlgEquiv_gaussPoly' : Polynomial.mapAlgEquiv oneVarEquiv gaussPoly' = gaussPoly := by
  rw [gaussPoly', gaussPoly, gaussQ]
  simp only [Polynomial.coe_mapAlgEquiv, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe,
    map_add, map_mul, map_pow, oneVarEquiv_C, oneVarEquiv_X]

/-- `E(a, b) = a² - 4b² - 4`. -/
theorem eval_gaussE (a b : ℂ) : MvPolynomial.eval ![a, b] gaussE = a ^ 2 - 4 * b ^ 2 - 4 := by
  show MvPolynomial.eval (Fin.cons a ![b]) gaussE = _
  rw [MvPolynomial.eval_eq_eval_mv_eval', gaussE, AlgEquiv.apply_symm_apply]
  simp [gaussPoly']
  try ring

/-- `(y - i) ⊂ ℂ[y]` is prime. -/
theorem isPrime_span_X_sub_I :
    (Ideal.span {Polynomial.X - Polynomial.C I} : Ideal (Polynomial ℂ)).IsPrime :=
  (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero I)).2 (Polynomial.prime_X_sub_C I)

theorem C_I_sq : (Polynomial.C I : Polynomial ℂ) ^ 2 = -1 := by
  rw [← Polynomial.C_pow, I_sq, Polynomial.C_neg, Polynomial.C_1]

/-- `-4y² - 4 = (y - i)(-4y - 4i)`. -/
theorem gaussQ_factor :
    gaussQ = (Polynomial.X - Polynomial.C I) *
      (Polynomial.C (-4) * Polynomial.X + Polynomial.C (-4) * Polynomial.C I) := by
  rw [gaussQ]
  linear_combination (Polynomial.C (-4 : ℂ)) * C_I_sq

theorem gaussPoly_coeff_zero : gaussPoly.coeff 0 = gaussQ := by
  rw [gaussPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    if_neg (show (0 : ℕ) ≠ 2 by norm_num), if_pos rfl, zero_add]

theorem gaussPoly_coeff_one : gaussPoly.coeff 1 = 0 := by
  rw [gaussPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    if_neg (show (1 : ℕ) ≠ 2 by norm_num), if_neg (show (1 : ℕ) ≠ 0 by norm_num), zero_add]

/-- `x² - (4y² + 4)` is Eisenstein at `(y - i)`: `-4y² - 4 = -4(y - i)(y + i)` is divisible by
`y - i` but not by `(y - i)²`. -/
theorem gaussPoly_isEisensteinAt :
    gaussPoly.IsEisensteinAt (Ideal.span {Polynomial.X - Polynomial.C I}) where
  leading := by
    rw [gaussPoly, Polynomial.leadingCoeff_X_pow_add_C two_pos]
    exact (Ideal.ne_top_iff_one _).1 isPrime_span_X_sub_I.ne_top
  mem := by
    intro n hn
    rw [gaussPoly, Polynomial.natDegree_X_pow_add_C] at hn
    interval_cases n
    · rw [gaussPoly_coeff_zero, gaussQ_factor]
      exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
    · rw [gaussPoly_coeff_one]
      exact Ideal.zero_mem _
  notMem := by
    rw [gaussPoly_coeff_zero, gaussQ_factor, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two]
    intro h
    have h1 := (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero I)).1 h
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      at h1
    exact I_ne_zero (by linear_combination (-1 / 8 : ℂ) * h1)

theorem irreducible_gaussPoly : Irreducible gaussPoly :=
  gaussPoly_isEisensteinAt.irreducible isPrime_span_X_sub_I
    (Polynomial.monic_X_pow_add_C gaussQ two_ne_zero).isPrimitive
    (by rw [gaussPoly, Polynomial.natDegree_X_pow_add_C]; norm_num)

/-- `E = x² - 4y² - 4` does not factorise. -/
theorem irreducible_gaussE : Irreducible gaussE := by
  have h1 : Irreducible gaussPoly' := by
    rw [← MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv oneVarEquiv), mapAlgEquiv_gaussPoly']
    exact irreducible_gaussPoly
  rw [gaussE]
  exact (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ 1).symm).2 h1

/-- The classical spectral curve of the Gaussian matrix model on the Riemann sphere `ℂP¹`:
`x = z + 1/z`, `y = (z - 1/z)/2`, both meromorphic (simple poles at `0` and `∞`), on the
irreducible conic `E = x² - 4y² - 4` (Eisenstein at `y - i`), with two simple branch points
`z = ±1` (`x(±1) = ±2`), at which `y` is holomorphic with `dy = dz ≠ 0`, and `(x, y)`
injective off `{0, ∞}` (`z = x/2 + y`). Non-degenerate: a compact connected carrier, degree `2`
in each variable, two branch points.

See more: Eynard–Orantin §10.1.2, Eqs. (10-10)–(10-12), printed p. 49, the one-cut Gaussian
curve `y² = x²/4 - 1`; the definition is §3, Eqs. (3-1)–(3-2), p. 11. -/
def gaussianClassicalCurve : ClassicalSpectralCurve (OnePoint ℂ) where
  x := gX
  y := gY
  meromorphicAt_x := meromorphicAt_gX
  meromorphicAt_y := meromorphicAt_gY
  E := gaussE
  irreducible_E := irreducible_gaussE
  eval_E := fun p hx _ => by
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hx
    rw [eval_gaussE, gX_coe, gY_coe]
    linear_combination 4 * mul_inv_cancel₀ ha
  simple_branchPoint := simple_branchPoint_gX
  analyticAt_y_of_isBranchPoint := analyticAt_gY_of_isBranchPoint
  deriv_y_ne_zero_of_isBranchPoint := deriv_gY_ne_zero_of_isBranchPoint
  exists_finite_injOn := injOn_gXY

theorem gaussianClassicalCurve_x : gaussianClassicalCurve.x = gX := rfl

theorem gaussianClassicalCurve_y : gaussianClassicalCurve.y = gY := rfl

/-- The branch values are `x(1) = 2` and `x(-1) = -2`. -/
theorem gaussianClassicalCurve_x_one : gaussianClassicalCurve.x ((1 : ℂ) : OnePoint ℂ) = 2 := by
  rw [gaussianClassicalCurve_x, gX_coe]
  norm_num

theorem gaussianClassicalCurve_x_neg_one :
    gaussianClassicalCurve.x ((-1 : ℂ) : OnePoint ℂ) = -2 := by
  rw [gaussianClassicalCurve_x, gX_coe]
  norm_num

/-- `y² = x²/4 - 1` on the finite points. -/
theorem gaussianClassicalCurve_sq (z : ℂ) (hz : z ≠ 0) :
    gaussianClassicalCurve.y (z : OnePoint ℂ) ^ 2 =
      gaussianClassicalCurve.x (z : OnePoint ℂ) ^ 2 / 4 - 1 := by
  rw [gaussianClassicalCurve_x, gaussianClassicalCurve_y, gX_coe, gY_coe]
  linear_combination (-1 : ℂ) * mul_inv_cancel₀ hz

/-- The principal square root `√z = z ^ (1/2)`. -/
def rt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem rt_sq (z : ℂ) : rt z ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2

theorem rt_ne_zero {z : ℂ} (hz : z ≠ 0) : rt z ≠ 0 := fun h =>
  hz ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem continuousAt_rt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt rt z :=
  continuousAt_cpow_const hz

/-- The generic values of `x`: those with `x² - 4` off the closed negative real axis, where the
principal branch of `√(x² - 4)` is continuous. -/
def sheetDomain : Set ℂ := {x | x ^ 2 - 4 ∈ slitPlane}

theorem isOpen_sheetDomain : IsOpen sheetDomain :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- Off the real and imaginary axes `x² - 4` has nonzero imaginary part, so lies in the slit
plane; those points are dense. -/
theorem dense_sheetDomain : Dense sheetDomain := by
  have h1 : Dense {x : ℂ | x.re ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_re
  have h2 : Dense {x : ℂ | x.im ≠ 0} :=
    (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im
  have h3 : IsOpen {x : ℂ | x.re ≠ 0} := isOpen_compl_singleton.preimage Complex.continuous_re
  refine (h1.inter_of_isOpen_left h2 h3).mono fun x hx => ?_
  show x ^ 2 - 4 ∈ slitPlane
  rw [mem_slitPlane_iff]
  right
  have : (x ^ 2 - 4).im = 2 * x.re * x.im := by
    simp [sq]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hx.1) hx.2

theorem sq_sub_four_ne_zero {x : ℂ} (hx : x ∈ sheetDomain) : x ^ 2 - 4 ≠ 0 :=
  slitPlane_ne_zero hx

/-- The signs `+1, -1` of the two sheets. -/
def sgn : Fin 2 → ℂ := ![1, -1]

theorem sgn_sq (i : Fin 2) : sgn i ^ 2 = 1 := by
  fin_cases i <;> simp [sgn]

theorem sgn_injective : Function.Injective sgn := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [sgn] at h)

/-- The sheet `p_i(x) = (x ± √(x² - 4))/2`, a finite point of `ℂP¹`. -/
def gaussSheet (i : Fin 2) (x : ℂ) : OnePoint ℂ :=
  (((x + sgn i * rt (x ^ 2 - 4)) / 2 : ℂ) : OnePoint ℂ)

theorem continuousOn_gaussSheet (i : Fin 2) : ContinuousOn (gaussSheet i) sheetDomain := by
  have h : ContinuousOn (fun x : ℂ => (x + sgn i * rt (x ^ 2 - 4)) / 2) sheetDomain := by
    intro x hx
    have h : ContinuousAt (fun x : ℂ => rt (x ^ 2 - 4)) x :=
      ContinuousAt.comp (f := fun x : ℂ => x ^ 2 - 4) (continuousAt_rt (z := x ^ 2 - 4) hx)
        (by fun_prop)
    exact ((continuousAt_id.add (continuousAt_const.mul h)).div_const 2).continuousWithinAt
  exact continuous_coe.comp_continuousOn h

/-- The two sheets over a generic `x` are the two roots of `z² - xz + 1`; their product is `1`. -/
theorem gaussSheet_mul {x : ℂ} (i : Fin 2) :
    (x + sgn i * rt (x ^ 2 - 4)) / 2 * ((x - sgn i * rt (x ^ 2 - 4)) / 2) = 1 := by
  linear_combination (-(rt (x ^ 2 - 4) ^ 2) / 4) * sgn_sq i - (1 / 4 : ℂ) * rt_sq (x ^ 2 - 4)

theorem injective_gaussSheet {x : ℂ} (hx : x ∈ sheetDomain) :
    Function.Injective fun i => gaussSheet i x := by
  intro i j h
  simp only [gaussSheet, coe_eq_coe] at h
  apply sgn_injective
  apply mul_right_cancel₀ (rt_ne_zero (sq_sub_four_ne_zero hx))
  linear_combination 2 * h

/-- The sheets exhaust the fibre of `x` over a generic value (the poles `0`, `∞` lie over `∞`). -/
theorem mem_xFibre_gX_iff {x : ℂ} (p : OnePoint ℂ) :
    p ∈ xFibre gX x ↔ ∃ i, gaussSheet i x = p := by
  constructor
  · rintro ⟨hp, hpx⟩
    obtain ⟨a, ha, rfl⟩ := (analyticAt_gX_chart_iff p).1 hp
    rw [gX_coe] at hpx
    have hq : (a - (x + sgn 0 * rt (x ^ 2 - 4)) / 2) *
        (a - (x + sgn 1 * rt (x ^ 2 - 4)) / 2) = 0 := by
      simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination a * hpx - mul_inv_cancel₀ ha - (1 / 4 : ℂ) * rt_sq (x ^ 2 - 4)
    rcases mul_eq_zero.1 hq with h0 | h1
    · exact ⟨0, by rw [gaussSheet, coe_eq_coe]; exact (sub_eq_zero.1 h0).symm⟩
    · exact ⟨1, by rw [gaussSheet, coe_eq_coe]; exact (sub_eq_zero.1 h1).symm⟩
  · rintro ⟨i, rfl⟩
    have hm := gaussSheet_mul (x := x) i
    refine ⟨?_, ?_⟩
    · rw [gaussSheet, gX_comp_coe, extChartAt_coe_apply]
      exact analyticAt_add_inv (left_ne_zero_of_mul_eq_one hm)
    · rw [gaussSheet, gX_coe, ← eq_inv_of_mul_eq_one_right hm]
      ring

/-- The two `x`-sheets of the Gaussian curve `x = z + 1/z` on `ℂP¹`: over the dense open set of
`x` with `x² - 4` off the closed negative real axis, the continuous branches
`p_0(x) = (x + √(x² - 4))/2`, `p_1(x) = (x - √(x² - 4))/2` (principal square root), distinct,
exhausting the fibre `{z : z + 1/z = x}` (the poles `0`, `∞` lie over `x = ∞`).
Non-degenerate: `2` sheets on a named carrier, the curve's own `x`.

See more: Eynard–Orantin §3.1.1, Eq. (3-3), printed p. 12, read on the Gaussian curve of
§10.1.2, p. 49. -/
def gaussianSheets : SheetLabelling gX 2 where
  domain := sheetDomain
  isOpen_domain := isOpen_sheetDomain
  dense_domain := dense_sheetDomain
  sheet := gaussSheet
  continuousOn_sheet := continuousOn_gaussSheet
  injective_sheet := fun _ hx => injective_gaussSheet hx
  mem_xFibre_iff := fun _ _ => mem_xFibre_gX_iff

/-- The sheet labelling is one of the classical spectral curve's own `x`. -/
def gaussianSheets' : SheetLabelling gaussianClassicalCurve.x 2 := gaussianSheets

/-- Over `x = 5/2` the sheets are `z = 2` and `z = 1/2`. -/
theorem gaussianSheets_sheet_zero : gaussianSheets.sheet 0 (5 / 2) = ((2 : ℂ) : OnePoint ℂ) := by
  show (((5 / 2 + sgn 0 * rt ((5 / 2) ^ 2 - 4)) / 2 : ℂ) : OnePoint ℂ) = _
  have h : rt ((5 / 2 : ℂ) ^ 2 - 4) = 3 / 2 := by
    rw [show ((5 / 2 : ℂ) ^ 2 - 4) = (3 / 2) ^ 2 by norm_num]
    exact Complex.sq_cpow_two_inv (by norm_num)
  rw [h, coe_eq_coe]
  simp [sgn]
  norm_num

/-- A one-form of the first kind on `ℂP¹` vanishes off a discrete set: its coefficient in the
affine chart agrees off a discrete set with an entire function, which tends to `0` at `∞` (the
form has no pole there, and `dz = -dw/w²`), so is `0` by Liouville. -/
theorem eventually_eq_zero_of_isFirstKind (η : OnePoint ℂ → ℂ) (hη : IsFirstKind η) :
    ∀ᶠ p in Filter.codiscrete (OnePoint ℂ), η p = 0 := by
  have hcoe : ∀ a z : ℂ, chartCoeff η (a : OnePoint ℂ) z = η (z : OnePoint ℂ) := fun a z => by
    show η (z : OnePoint ℂ) * deriv (fun w : ℂ => w) z = η (z : OnePoint ℂ)
    rw [deriv_id'', mul_one]
  have haff : ∀ w : ℂ, affine (invCoordSymm w) = w⁻¹ := fun w => by
    by_cases hw : w = 0
    · rw [hw, invCoordSymm_zero, affine_infty, inv_zero]
    · rw [invCoordSymm_of_ne hw, affine_coe]
  have hinf : ∀ w : ℂ, w ≠ 0 →
      chartCoeff η ∞ w = η ((w⁻¹ : ℂ) : OnePoint ℂ) * -(w ^ 2)⁻¹ := fun w hw => by
    show η (invCoordSymm w) * deriv (extChartAt 𝓘(ℂ) (invCoordSymm w) ∘ invCoordSymm) w = _
    rw [invCoordSymm_of_ne hw]
    show η _ * deriv (fun w' => affine (invCoordSymm w')) w = _
    simp_rw [haff]
    rw [deriv_inv]
  set F : ℂ → ℂ := fun z => η z with hFdef
  have hloc : ∀ z, MeromorphicAt F z ∧ 0 ≤ meromorphicOrderAt F z := fun z => by
    have h1 := hη.1 (z : OnePoint ℂ)
    have h2 := hη.2 (z : OnePoint ℂ)
    rw [show chartCoeff η (z : OnePoint ℂ) = F from funext fun w => hcoe z w,
      extChartAt_coe_apply] at h1 h2
    exact ⟨h1, h2⟩
  have hM : MeromorphicOn F Set.univ := fun z _ => (hloc z).1
  set G := toMeromorphicNFOn F Set.univ
  have hFG : F =ᶠ[Filter.codiscrete ℂ] G := toMeromorphicNFOn_eqOn_codiscrete hM
  have hG : Differentiable ℂ G := fun z => by
    have hnf := meromorphicNFOn_toMeromorphicNFOn F Set.univ (Set.mem_univ z)
    refine (hnf.meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_).differentiableAt
    rw [meromorphicOrderAt_toMeromorphicNFOn hM (Set.mem_univ z)]
    exact (hloc z).2
  have hev : ∀ z, F =ᶠ[𝓝[≠] z] G := fun z => by
    have h := mem_codiscrete.1 hFG z
    rwa [disjoint_principal_right, compl_compl] at h
  have htend : ∀ z, Tendsto F (𝓝[≠] z) (𝓝 (G z)) := fun z =>
    ((hG z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev z).symm
  have hi1 := hη.1 (∞ : OnePoint ℂ)
  have hi2 := hη.2 (∞ : OnePoint ℂ)
  rw [extChartAt_infty_apply] at hi1 hi2
  set H := toMeromorphicNFAt (chartCoeff η ∞) 0
  have hH : AnalyticAt ℂ H 0 :=
    (hi1.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt).1 hi2
  have hU : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ H w ∧ (w ≠ 0 → chartCoeff η ∞ w = H w) := by
    have h := hi1.eq_nhdsNE_toMeromorphicNFAt
    rw [EventuallyEq, eventually_nhdsWithin_iff] at h
    filter_upwards [hH.eventually_analyticAt, h] with w hw1 hw2
    exact ⟨hw1, fun hw => hw2 hw⟩
  obtain ⟨U, hUsub, hUo, hU0⟩ := mem_nhds_iff.1 hU
  set S : Set ℂ := {0}ᶜ ∩ Inv.inv ⁻¹' U
  have hSo : IsOpen S := continuousOn_inv₀.isOpen_inter_preimage isOpen_compl_singleton hUo
  set K : ℂ → ℂ := fun s => -(H s⁻¹ * s⁻¹ ^ 2)
  have hFK : ∀ z ∈ S, F =ᶠ[𝓝 z] K := fun z hz => by
    filter_upwards [hSo.mem_nhds hz] with s hs
    have hs0 : s ≠ 0 := hs.1
    have h := (hUsub hs.2).2 (inv_ne_zero hs0)
    rw [hinf _ (inv_ne_zero hs0), inv_inv] at h
    simp only [hFdef, K, ← h]
    field_simp
  have hKc : ∀ z ∈ S, ContinuousAt K z := fun z hz => by
    have hz0 : z ≠ 0 := hz.1
    have hHz : ContinuousAt H z⁻¹ := (hUsub hz.2).1.continuousAt
    exact ((hHz.comp (continuousAt_inv₀ hz0)).mul ((continuousAt_inv₀ hz0).pow 2)).neg
  have hGK : ∀ z ∈ S, G z = K z := fun z hz => by
    have h1 : Tendsto F (𝓝[≠] z) (𝓝 (K z)) :=
      ((hKc z hz).tendsto.mono_left nhdsWithin_le_nhds).congr'
        ((hFK z hz).filter_mono nhdsWithin_le_nhds).symm
    exact tendsto_nhds_unique (htend z) h1
  have hSb : ∀ᶠ z in Bornology.cobounded ℂ, z ∈ S := by
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ),
      Filter.tendsto_inv₀_cobounded.eventually (hUo.mem_nhds hU0)] with z h1 h2
    exact ⟨h1, h2⟩
  have hKt : Tendsto K (Bornology.cobounded ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℂ => H s⁻¹) (Bornology.cobounded ℂ) (𝓝 (H 0)) :=
      hH.continuousAt.tendsto.comp Filter.tendsto_inv₀_cobounded
    have h2 : Tendsto (fun s : ℂ => s⁻¹ ^ 2) (Bornology.cobounded ℂ) (𝓝 (0 ^ 2)) :=
      Filter.tendsto_inv₀_cobounded.pow 2
    rw [show (0 : ℂ) = -(H 0 * 0 ^ 2) by simp]
    exact (h1.mul h2).neg
  have hGt : Tendsto G (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine hKt.congr' ?_
    filter_upwards [hSb] with z hz
    exact (hGK z hz).symm
  have hG0 : ∀ z, G z = 0 := fun z => Differentiable.apply_eq_of_tendsto_cocompact hG z hGt
  refine mem_codiscrete.2 fun x => ?_
  rw [disjoint_principal_right, compl_compl]
  induction x using OnePoint.rec with
  | infty =>
    show ∀ᶠ y in 𝓝[≠] (∞ : OnePoint ℂ), η y = 0
    rw [nhdsNE_infty_eq, Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      Filter.eventually_map]
    filter_upwards [hSb] with z hz
    show F z = 0
    rw [(hFK z hz).eq_of_nhds, ← hGK z hz, hG0]
  | coe z =>
    have hFz : ∀ᶠ s in 𝓝[≠] z, F s = 0 := by
      filter_upwards [hev z] with s hs
      rw [hs, hG0]
    have hs : ∀ᶠ y in 𝓝[≠] (z : OnePoint ℂ), y ≠ ∞ :=
      nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds (coe_ne_infty z))
    have hte : Tendsto affine (𝓝[≠] (z : OnePoint ℂ)) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (affineChart.continuousAt (show (z : OnePoint ℂ) ∈ affineChart.source from
          coe_ne_infty z)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hs, self_mem_nhdsWithin] with y hy hne
        obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hy
        intro h
        change w = z at h
        subst h
        exact hne (Set.mem_singleton _)
    filter_upwards [hte.eventually hFz, hs] with y hy hys
    obtain ⟨w, rfl⟩ := ne_infty_iff_exists.1 hys
    exact hy

/-- It shows the fields are jointly satisfiable and
clears nothing else; the genuine model is `gaussianFamily` below. -/
def emptyBranchValueFamily : BranchValueFamily 0 0 (fun _ : Fin 0 → ℂ => OnePoint ℂ) where
  base := ∅
  isOpen_base := isOpen_empty
  curve := fun _ => gaussianClassicalCurve
  cycles := fun _ =>
    { cycleA := Fin.elim0
      continuous_cycleA := fun i => i.elim0
      contMDiffOn_cycleA := fun i => i.elim0
      cycleA_zero := fun i => i.elim0
      form := Fin.elim0
      isFirstKind_form := fun i => i.elim0
      exists_eventuallyEq_sum_of_isFirstKind := fun η hη => ⟨Fin.elim0, by
        simpa only [Fin.sum_univ_zero] using eventually_eq_zero_of_isFirstKind η hη⟩
      integralAlong_cycleA := fun i => i.elim0 }
  bergman := fun _ _ _ => 0
  isBergmanKernel := fun _ h => (Set.notMem_empty _ h).elim
  branchPoint := fun _ => Fin.elim0
  injective_branchPoint := fun _ h => (Set.notMem_empty _ h).elim
  isBranchPoint_iff := fun _ h => (Set.notMem_empty _ h).elim
  branchChart := fun _ i => i.elim0
  x_branchPoint := fun _ h => (Set.notMem_empty _ h).elim
  analyticAt_bergman := fun _ h => (Set.notMem_empty _ h).elim

/-- `U(s) = s/2 + √(1 + s²/4)`, the root of `u² - su - 1 = 0` with `U(0) = 1`. -/
def bU (s : ℂ) : ℂ := s / 2 + rt (1 + s ^ 2 / 4)

theorem bU_mul (s : ℂ) : bU s * (rt (1 + s ^ 2 / 4) - s / 2) = 1 := by
  rw [bU]
  linear_combination rt_sq (1 + s ^ 2 / 4)

theorem bU_ne_zero (s : ℂ) : bU s ≠ 0 := left_ne_zero_of_mul_eq_one (bU_mul s)

theorem bU_inv (s : ℂ) : (bU s)⁻¹ = rt (1 + s ^ 2 / 4) - s / 2 :=
  inv_eq_of_mul_eq_one_right (bU_mul s)

/-- `U(s) - 1/U(s) = s`. -/
theorem bU_sub_inv (s : ℂ) : bU s - (bU s)⁻¹ = s := by
  rw [bU_inv, bU]
  ring

theorem bU_zero : bU 0 = 1 := by simp [bU, rt]

/-- `U² + 1 = 2U√(1 + s²/4)`. -/
theorem bU_sq_add_one (s : ℂ) : bU s ^ 2 + 1 = 2 * bU s * rt (1 + s ^ 2 / 4) := by
  rw [bU]
  linear_combination (-1 : ℂ) * rt_sq (1 + s ^ 2 / 4)

theorem bU_sq_add_one_ne_zero {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) : bU s ^ 2 + 1 ≠ 0 := by
  rw [bU_sq_add_one]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (bU_ne_zero s)) (rt_ne_zero (slitPlane_ne_zero hs))

theorem rt_one : rt 1 = 1 := by simp [rt]

/-- The principal square root has positive real part on the slit plane. -/
theorem re_rt_pos {w : ℂ} (hw : w ∈ slitPlane) : 0 < (rt w).re := by
  rw [rt, cpow_inv_two_re]
  apply Real.sqrt_pos.2
  rcases mem_slitPlane_iff.1 hw with h | h
  · have := norm_nonneg w
    linarith
  · have h1 := Complex.abs_re_lt_norm.2 h
    have h2 := neg_abs_le w.re
    linarith

/-- `√(u²) = u` when `Re u > 0`. -/
theorem rt_sq_of_re_pos {u : ℂ} (h : 0 < u.re) : rt (u ^ 2) = u := sq_cpow_two_inv h

theorem sq_mem_slitPlane {u : ℂ} (h : 0 < u.re) : u ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : u.im = 0
  · left
    have : (u ^ 2).re = u.re * u.re := by simp [sq, him]
    rw [this]
    positivity
  · right
    have : (u ^ 2).im = 2 * u.re * u.im := by
      simp [sq]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h.ne') him

theorem re_one_add_sq_div_four (s : ℂ) :
    (1 + s ^ 2 / 4).re = 1 + (s.re ^ 2 - s.im ^ 2) / 4 := by
  simp [sq]

theorem sq_norm_eq (s : ℂ) : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem re_one_add_sq_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < (1 + s ^ 2 / 4).re := by
  rw [re_one_add_sq_div_four]
  have h := sq_norm_eq s
  nlinarith [norm_nonneg s, sq_nonneg s.re, sq_nonneg s.im]

theorem one_add_sq_mem_slitPlane {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ^ 2 / 4 ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (re_one_add_sq_pos hs))

/-- On the unit disc `U` has positive real part (it is the root near `1`). -/
theorem re_bU_pos {s : ℂ} (hs : ‖s‖ < 1) : 0 < (bU s).re := by
  have hn : 1 - ‖s‖ ^ 2 / 4 ≤ ‖1 + s ^ 2 / 4‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + s ^ 2 / 4‖ + ‖s ^ 2 / 4‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 + s ^ 2 / 4) - s ^ 2 / 4‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have h2 : ‖s ^ 2 / 4‖ = ‖s‖ ^ 2 / 4 := by simp [norm_pow]
    rw [h2, norm_one] at h1
    linarith
  have hsq := sq_norm_eq s
  have hre := re_one_add_sq_div_four s
  have key : |s.re / 2| < √((‖1 + s ^ 2 / 4‖ + (1 + s ^ 2 / 4).re) / 2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    nlinarith [norm_nonneg s, sq_nonneg s.re, sq_nonneg s.im]
  have hs2 : (bU s).re = s.re / 2 + √((‖1 + s ^ 2 / 4‖ + (1 + s ^ 2 / 4).re) / 2) := by
    rw [bU, add_re, rt, cpow_inv_two_re]
    simp
  rw [hs2]
  linarith [neg_abs_le (s.re / 2)]

/-- `U(t - 1/t) = t` when `Re t > 0`. -/
theorem bU_sub_inv_of_re_pos {t : ℂ} (ht : 0 < t.re) : bU (t - t⁻¹) = t := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have hre : 0 < ((t + t⁻¹) / 2).re := by
    have hn : 0 < normSq t := normSq_pos.2 ht0
    simp only [div_ofNat_re, add_re, inv_re]
    positivity
  have h1 : 1 + (t - t⁻¹) ^ 2 / 4 = ((t + t⁻¹) / 2) ^ 2 := by
    field_simp
    ring
  rw [bU, h1, rt_sq_of_re_pos hre]
  ring

theorem analyticAt_bU {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) : AnalyticAt ℂ bU s := by
  have h : AnalyticAt ℂ (fun s : ℂ => rt (1 + s ^ 2 / 4)) s :=
    (analyticAt_const.add ((analyticAt_id.pow 2).div_const)).cpow analyticAt_const hs
  exact (analyticAt_id.div_const).add h

/-- `U' = U²/(U² + 1)`, from `U - 1/U = s`. -/
theorem hasDerivAt_bU {s : ℂ} (hs : 1 + s ^ 2 / 4 ∈ slitPlane) :
    HasDerivAt bU (bU s ^ 2 / (bU s ^ 2 + 1)) s := by
  have hd := (analyticAt_bU hs).differentiableAt.hasDerivAt
  have h1 := hd.sub (hd.inv (bU_ne_zero s))
  have h2 : bU - bU⁻¹ = fun y => y := funext fun y => bU_sub_inv y
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_id' s)
  have ha := bU_ne_zero s
  have ha1 := bU_sq_add_one_ne_zero hs
  have e : deriv bU s - -deriv bU s / bU s ^ 2 = deriv bU s * (bU s ^ 2 + 1) / bU s ^ 2 := by
    field_simp
    ring
  rw [e, div_eq_one_iff_eq (pow_ne_zero 2 ha)] at h3
  have hD : deriv bU s = bU s ^ 2 / (bU s ^ 2 + 1) := by
    rw [eq_div_iff ha1]
    exact h3
  rw [← hD]
  exact hd

/-- The derivative of `ζ ↦ εU(ζ/c)²`. -/
theorem hasDerivAt_branchInv (ε c : ℂ) {z : ℂ} (hs : 1 + (z / c) ^ 2 / 4 ∈ slitPlane) :
    HasDerivAt (fun w => ε * bU (w / c) ^ 2)
      (ε * (2 * bU (z / c) * (bU (z / c) ^ 2 / (bU (z / c) ^ 2 + 1) * c⁻¹))) z := by
  have h1 : HasDerivAt (fun w => bU (w / c)) (bU (z / c) ^ 2 / (bU (z / c) ^ 2 + 1) * c⁻¹) z := by
    have := (hasDerivAt_bU hs).comp z ((hasDerivAt_id' z).div_const c)
    rw [one_div] at this
    exact this
  exact ((h1.pow 2).const_mul ε).congr_deriv (by norm_num)

theorem analyticAt_sqrtPart (ε : ℂ) {z : ℂ} (hz : ε * z ∈ slitPlane) :
    AnalyticAt ℂ (fun z => rt (ε * z) - (rt (ε * z))⁻¹) z := by
  have h : AnalyticAt ℂ (fun z => rt (ε * z)) z :=
    (analyticAt_const.mul analyticAt_id).cpow analyticAt_const hz
  exact h.sub (h.inv (rt_ne_zero (slitPlane_ne_zero hz)))

theorem analyticAt_branchInv (ε c : ℂ) {ζ : ℂ} (hζ : ‖ζ / c‖ < 1) :
    AnalyticAt ℂ (fun ζ => ε * bU (ζ / c) ^ 2) ζ := by
  have h1 : AnalyticAt ℂ (fun ζ : ℂ => ζ / c) ζ := analyticAt_id.div_const
  have h2 : AnalyticAt ℂ (fun ζ => bU (ζ / c)) ζ :=
    (analyticAt_bU (one_add_sq_mem_slitPlane hζ)).comp (f := fun ζ : ℂ => ζ / c) h1
  exact analyticAt_const.mul (h2.pow 2)

/-- The chart `ζ = c (√(εz) - 1/√(εz))` on `ℂ`, from a neighbourhood of `z = ε` onto the disc
`|ζ| < |c|`, with inverse `ζ ↦ εU(ζ/c)²`; for `ε² = 1`, `c² = εr` it is the square-root chart of
`r (z + 1/z)` at `z = ε`. -/
def sqrtChart (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := c * (rt (ε * z) - (rt (ε * z))⁻¹)
  invFun ζ := ε * bU (ζ / c) ^ 2
  source := {z | ε * z ∈ slitPlane} ∩ (fun z => rt (ε * z) - (rt (ε * z))⁻¹) ⁻¹' {w | ‖w‖ < 1}
  target := {ζ | ‖ζ / c‖ < 1}
  map_source' z hz := by
    show ‖c * (rt (ε * z) - (rt (ε * z))⁻¹) / c‖ < 1
    rw [mul_div_cancel_left₀ _ hc]
    exact hz.2
  map_target' ζ hζ := by
    have hre := re_bU_pos (show ‖ζ / c‖ < 1 from hζ)
    have he : ε * (ε * bU (ζ / c) ^ 2) = bU (ζ / c) ^ 2 := by
      rw [← mul_assoc, ← sq, hε, one_mul]
    refine ⟨?_, ?_⟩
    · show ε * (ε * bU (ζ / c) ^ 2) ∈ slitPlane
      rw [he]
      exact sq_mem_slitPlane hre
    · show ‖rt (ε * (ε * bU (ζ / c) ^ 2)) - (rt (ε * (ε * bU (ζ / c) ^ 2)))⁻¹‖ < 1
      rw [he, rt_sq_of_re_pos hre, bU_sub_inv]
      exact hζ
  left_inv' z hz := by
    have ht := re_rt_pos hz.1
    show ε * bU (c * (rt (ε * z) - (rt (ε * z))⁻¹) / c) ^ 2 = z
    rw [mul_div_cancel_left₀ _ hc, bU_sub_inv_of_re_pos ht, rt_sq, ← mul_assoc, ← sq, hε,
      one_mul]
  right_inv' ζ hζ := by
    have hre := re_bU_pos (show ‖ζ / c‖ < 1 from hζ)
    show c * (rt (ε * (ε * bU (ζ / c) ^ 2)) - (rt (ε * (ε * bU (ζ / c) ^ 2)))⁻¹) = ζ
    rw [← mul_assoc ε ε, ← sq, hε, one_mul, rt_sq_of_re_pos hre, bU_sub_inv,
      mul_div_cancel₀ _ hc]
  open_source := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (isOpen_slitPlane.preimage (continuous_const.mul continuous_id))
      (isOpen_lt continuous_norm continuous_const)
    exact fun z hz => (analyticAt_sqrtPart ε hz).continuousAt.continuousWithinAt
  open_target := isOpen_lt (continuous_norm.comp (continuous_id.div_const c)) continuous_const
  continuousOn_toFun := fun z hz =>
    (analyticAt_const.mul (analyticAt_sqrtPart ε hz.1)).continuousAt.continuousWithinAt
  continuousOn_invFun := fun ζ hζ =>
    (analyticAt_branchInv ε c (show ‖ζ / c‖ < 1 from hζ)).continuousAt.continuousWithinAt

theorem sqrtChart_symm_apply (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) (ζ : ℂ) :
    (sqrtChart ε c hε hc).symm ζ = ε * bU (ζ / c) ^ 2 := rfl

/-- The square-root chart is a holomorphic change of coordinates on `ℂ`. -/
theorem sqrtChart_mem_groupoid (ε c : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) :
    sqrtChart ε c hε hc ∈ contDiffGroupoid ⊤ 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, Set.preimage_id, Set.range_id, Set.inter_univ]
  refine ⟨?_, ?_⟩
  · have h : AnalyticOn ℂ (sqrtChart ε c hε hc) (sqrtChart ε c hε hc).source := fun z hz =>
      (analyticAt_const.mul (analyticAt_sqrtPart ε hz.1)).analyticWithinAt
    exact h.contDiffOn (sqrtChart ε c hε hc).open_source.uniqueDiffOn
  · have h : AnalyticOn ℂ (sqrtChart ε c hε hc).symm (sqrtChart ε c hε hc).target :=
      fun ζ hζ => (analyticAt_branchInv ε c (show ‖ζ / c‖ < 1 from hζ)).analyticWithinAt
    exact h.contDiffOn (sqrtChart ε c hε hc).open_target.uniqueDiffOn

/-- A chart of `ℂP¹` followed by a holomorphic change of coordinates is a holomorphic chart. -/
theorem trans_mem_maximalAtlas {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    {f : OpenPartialHomeomorph ℂ ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ⊤ (OnePoint ℂ))
    (hf : f ∈ contDiffGroupoid ⊤ 𝓘(ℂ)) :
    e.trans f ∈ IsManifold.maximalAtlas 𝓘(ℂ) ⊤ (OnePoint ℂ) := by
  refine mem_maximalAtlas_iff.2 fun e' he' => ?_
  obtain ⟨h1, h2⟩ := mem_maximalAtlas_iff.1 he e' he'
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ⊤ 𝓘(ℂ)).trans ((contDiffGroupoid ⊤ 𝓘(ℂ)).symm hf) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ⊤ 𝓘(ℂ)).trans h2 hf

/-- `r(z + 1/z) = r(ε + 1/ε) + c²(t - 1/t)²` when `z = εt²`, `c² = εr`, `ε² = 1`. -/
theorem gauss_eq_sq_aux {m r ε c z t : ℂ} (hε : ε ^ 2 = 1) (hcr : c ^ 2 = ε * r)
    (ht : t ^ 2 = ε * z) (ht0 : t ≠ 0) :
    m + r * (z + z⁻¹) = m + r * (ε + ε⁻¹) + (c * (t - t⁻¹)) ^ 2 := by
  have hεi : ε⁻¹ = ε := inv_eq_of_mul_eq_one_right (by rw [← sq, hε])
  have hz : z = ε * t ^ 2 := by rw [ht, ← mul_assoc, ← sq, hε, one_mul]
  have hzi : z⁻¹ = ε * t⁻¹ ^ 2 := by rw [hz, mul_inv, hεi, inv_pow]
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
  rw [hzi, hεi, hz]
  linear_combination (-(t - t⁻¹) ^ 2) * hcr + (2 * ε * r) * htt

/-- The square-root chart of `x = m + r(z + 1/z)` on `ℂP¹` at the branch point `z = ε`
(`ε = ±1`): `ζ = c(√(εz) - 1/√(εz))` with `c² = εr`, so that `x = x(ε) + ζ²`. -/
def gaussBranchChart (m : ℂ) {r ε c : ℂ} (hε : ε ^ 2 = 1) (hc : c ≠ 0) (hcr : c ^ 2 = ε * r) :
    SimpleBranchChart (fun p : OnePoint ℂ => m + r * gX p) ((ε : ℂ) : OnePoint ℂ) where
  chart := affineChart.trans (sqrtChart ε c hε hc)
  mem_maximalAtlas := trans_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas ((0 : ℂ) : OnePoint ℂ)) (sqrtChart_mem_groupoid ε c hε hc)
  mem_source := by
    have h1 : ε * ε = 1 := by rw [← sq, hε]
    refine ⟨Set.mem_compl_singleton_iff.2 (coe_ne_infty ε), ?_, ?_⟩
    · show ε * ε ∈ slitPlane
      rw [h1]
      exact one_mem_slitPlane
    · show ‖rt (ε * ε) - (rt (ε * ε))⁻¹‖ < 1
      rw [h1, rt_one]
      simp
  map_base := by
    have h1 : ε * ε = 1 := by rw [← sq, hε]
    show c * (rt (ε * ε) - (rt (ε * ε))⁻¹) = 0
    rw [h1, rt_one]
    simp
  neg_mem_target z hz := by
    rw [OpenPartialHomeomorph.trans_target] at hz ⊢
    refine ⟨?_, Set.mem_univ _⟩
    show ‖-z / c‖ < 1
    rw [neg_div, norm_neg]
    exact hz.1
  eq_sq q hq := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    obtain ⟨z, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq.1)
    have hz : ε * z ∈ slitPlane := hq.2.1
    show m + r * gX z = m + r * gX ε + (c * (rt (ε * z) - (rt (ε * z))⁻¹)) ^ 2
    rw [gX_coe, gX_coe]
    exact gauss_eq_sq_aux hε hcr (rt_sq _) (rt_ne_zero (slitPlane_ne_zero hz))

theorem gaussBranchChart_symm_apply (m : ℂ) {r ε c : ℂ} (hε : ε ^ 2 = 1) (hc : c ≠ 0)
    (hcr : c ^ 2 = ε * r) (ζ : ℂ) :
    (gaussBranchChart m hε hc hcr).chart.symm ζ = ((ε * bU (ζ / c) ^ 2 : ℂ) : OnePoint ℂ) :=
  rfl

section AffineCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem analyticAt_const_add_mul_iff {f : ℂ → ℂ} {z : ℂ} (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    AnalyticAt ℂ (fun w => m + r * f w) z ↔ AnalyticAt ℂ f z := by
  refine ⟨fun h => ?_, fun h => analyticAt_const.add (analyticAt_const.mul h)⟩
  have h' : AnalyticAt ℂ (fun w => r⁻¹ * ((m + r * f w) - m)) z :=
    analyticAt_const.mul (h.sub analyticAt_const)
  refine h'.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [add_sub_cancel_left, inv_mul_cancel_left₀ hr]

theorem deriv_const_add_mul (f : ℂ → ℂ) (m r z : ℂ) :
    deriv (fun w => m + r * f w) z = r * deriv f z := by
  rw [deriv_const_add]
  exact congrFun (deriv_const_mul_field' r) z

theorem deriv_deriv_const_add_mul (f : ℂ → ℂ) (m r z : ℂ) :
    deriv (deriv fun w => m + r * f w) z = r * deriv (deriv f) z := by
  have : deriv (fun w => m + r * f w) = fun w => r * deriv f w :=
    funext fun w => deriv_const_add_mul f m r w
  rw [this]
  exact congrFun (deriv_const_mul_field' r) z

theorem comp_const_add_mul (f : Y → ℂ) (m r : ℂ) (p : Y) :
    (fun q => m + r * f q) ∘ (extChartAt 𝓘(ℂ) p).symm =
      fun w => m + r * (f ∘ (extChartAt 𝓘(ℂ) p).symm) w := rfl

theorem isBranchPoint_const_add_mul_iff (f : Y → ℂ) (m : ℂ) {r : ℂ} (hr : r ≠ 0) (p : Y) :
    IsBranchPoint (fun q => m + r * f q) p ↔ IsBranchPoint f p := by
  unfold IsBranchPoint
  rw [comp_const_add_mul, analyticAt_const_add_mul_iff m hr, deriv_const_add_mul, mul_eq_zero,
    or_iff_right hr]

/-- The substitution `E(x, y) ↦ E((x - m)/r, y)`. -/
def affineSubst (m r : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval
    ![MvPolynomial.C r⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C m), MvPolynomial.X 1]

/-- Its inverse `E(x, y) ↦ E(rx + m, y)`. -/
def affineSubstInv (m r : ℂ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C m, MvPolynomial.X 1]

/-- The substitution is an automorphism of `ℂ[x, y]` (`r ≠ 0`). -/
def affineSubstEquiv (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  AlgEquiv.ofAlgHom (affineSubst m r) (affineSubstInv m r)
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · simp only [affineSubst, affineSubstInv, AlgHom.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hr, map_one, one_mul, sub_add_cancel]
      · simp [affineSubst, affineSubstInv])
    (MvPolynomial.algHom_ext fun i => by
      fin_cases i
      · simp only [affineSubst, affineSubstInv, AlgHom.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
        rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul]
      · simp [affineSubst, affineSubstInv])

theorem eval_affineSubst (m : ℂ) {r : ℂ} (hr : r ≠ 0) (a b : ℂ) (E : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval ![m + r * a, b] (affineSubst m r E) = MvPolynomial.eval ![a, b] E := by
  have h1 : MvPolynomial.eval ![m + r * a, b] (affineSubst m r E) =
      ((MvPolynomial.aeval ![m + r * a, b]).comp (affineSubst m r)) E := rfl
  rw [h1, affineSubst, MvPolynomial.comp_aeval]
  have hf : (fun i => MvPolynomial.aeval ![m + r * a, b]
      (![MvPolynomial.C r⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C m), MvPolynomial.X 1] i)) =
      ![a, b] := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul, map_sub,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hr]
    · simp
  rw [hf]
  rfl

variable [IsManifold 𝓘(ℂ) ⊤ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]

/-- The classical spectral curve `(m + r x, y)` obtained from `(x, y)` by an affine change of `x`
(`r ≠ 0`), with plane equation `E((x - m)/r, y)`. -/
def affineCurve (C : ClassicalSpectralCurve Y) (m : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ClassicalSpectralCurve Y where
  x := fun p => m + r * C.x p
  y := C.y
  meromorphicAt_x := fun p =>
    (MeromorphicAt.const m _).add ((MeromorphicAt.const r _).mul (C.meromorphicAt_x p))
  meromorphicAt_y := C.meromorphicAt_y
  E := affineSubst m r C.E
  irreducible_E := (MulEquiv.irreducible_iff (affineSubstEquiv m hr)).2 C.irreducible_E
  eval_E := fun p hx hy => by
    show MvPolynomial.eval ![m + r * C.x p, C.y p] (affineSubst m r C.E) = 0
    rw [eval_affineSubst m hr]
    exact C.eval_E p ((analyticAt_const_add_mul_iff m hr).1 hx) hy
  simple_branchPoint := fun p hp => by
    rw [comp_const_add_mul, deriv_deriv_const_add_mul]
    exact mul_ne_zero hr
      (C.simple_branchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp))
  analyticAt_y_of_isBranchPoint := fun p hp =>
    C.analyticAt_y_of_isBranchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp)
  deriv_y_ne_zero_of_isBranchPoint := fun p hp =>
    C.deriv_y_ne_zero_of_isBranchPoint p ((isBranchPoint_const_add_mul_iff C.x m hr p).1 hp)
  exists_finite_injOn := by
    obtain ⟨s, hs, hinj⟩ := C.exists_finite_injOn
    refine ⟨s, hs, fun p hp q hq h => hinj hp hq ?_⟩
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨mul_left_cancel₀ hr (add_left_cancel h.1), h.2⟩

end AffineCurve

/-- The Bergman kernel `dz dz'/(z - z')²` of the Riemann sphere, as its coefficient in the charts
at its two points: `1/(z - z')²` at two finite points, `-1` when exactly one point is `∞`
(`dz/(z - b)² = -dw/(1 - bw)²` in `w = 1/z`), junk `0` at `(∞, ∞)`. -/
def sphereB (p q : OnePoint ℂ) : ℂ :=
  p.elim (q.elim 0 fun _ => -1) fun a => q.elim (-1) fun b => ((a - b) ^ 2)⁻¹

@[simp] theorem sphereB_coe_coe (a b : ℂ) :
    sphereB (a : OnePoint ℂ) (b : OnePoint ℂ) = ((a - b) ^ 2)⁻¹ := rfl

@[simp] theorem sphereB_infty_coe (b : ℂ) : sphereB ∞ (b : OnePoint ℂ) = -1 := rfl

@[simp] theorem sphereB_coe_infty (a : ℂ) : sphereB (a : OnePoint ℂ) ∞ = -1 := rfl

theorem extChartAt_coe_coe (a b : ℂ) :
    extChartAt 𝓘(ℂ) (a : OnePoint ℂ) (b : OnePoint ℂ) = b := rfl

theorem chartCoeff_coe (η : OnePoint ℂ → ℂ) (a z : ℂ) :
    chartCoeff η (a : OnePoint ℂ) z = η (z : OnePoint ℂ) := by
  show η (z : OnePoint ℂ) * deriv (fun w : ℂ => w) z = η (z : OnePoint ℂ)
  rw [deriv_id'', mul_one]

theorem affine_invCoordSymm (w : ℂ) : affine (invCoordSymm w) = w⁻¹ := by
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, affine_infty, inv_zero]
  · rw [invCoordSymm_of_ne hw, affine_coe]

theorem invCoord_invCoordSymm (w : ℂ) : invCoord (invCoordSymm w) = w := by
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, invCoord_infty]
  · rw [invCoordSymm_of_ne hw, invCoord_coe, inv_inv]

theorem chartCoeff_infty_of_ne (η : OnePoint ℂ → ℂ) {w : ℂ} (hw : w ≠ 0) :
    chartCoeff η ∞ w = η ((w⁻¹ : ℂ) : OnePoint ℂ) * -(w ^ 2)⁻¹ := by
  show η (invCoordSymm w) * deriv (extChartAt 𝓘(ℂ) (invCoordSymm w) ∘ invCoordSymm) w = _
  rw [invCoordSymm_of_ne hw]
  show η _ * deriv (fun w' => affine (invCoordSymm w')) w = _
  simp_rw [affine_invCoordSymm]
  rw [deriv_inv]

theorem chartCoeff_infty_zero (η : OnePoint ℂ → ℂ) : chartCoeff η ∞ 0 = η ∞ := by
  show η (invCoordSymm 0) * deriv (extChartAt 𝓘(ℂ) (invCoordSymm 0) ∘ invCoordSymm) 0 = η ∞
  rw [invCoordSymm_zero]
  show η ∞ * deriv (fun w' => invCoord (invCoordSymm w')) 0 = η ∞
  simp_rw [invCoord_invCoordSymm]
  rw [deriv_id'', mul_one]

/-- `dz dz'/(z - z')²` is the Bergman kernel of `ℂP¹` (genus `0`: no cycles to normalise on). -/
theorem isBergmanKernel_sphereB :
    IsBergmanKernel (Fin.elim0 : Fin 0 → ℝ → OnePoint ℂ) sphereB := by
  intro q
  refine ⟨?_, ?_, fun i => i.elim0⟩
  · intro p hpq
    induction q using OnePoint.rec with
    | infty =>
      obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 hpq
      have : chartCoeff (sphereB · ∞) (a : OnePoint ℂ) = fun _ => -1 :=
        funext fun z => chartCoeff_coe _ a z
      rw [this]
      exact analyticAt_const
    | coe b =>
      induction p using OnePoint.rec with
      | infty =>
        show AnalyticAt ℂ (chartCoeff (sphereB · b) ∞) 0
        have hc : ContinuousAt (fun w : ℂ => 1 - b * w) 0 := by fun_prop
        have hev : (fun w : ℂ => -((1 - b * w) ^ 2)⁻¹) =ᶠ[𝓝 0] chartCoeff (sphereB · b) ∞ := by
          filter_upwards [hc.eventually_ne (by simp : (1 : ℂ) - b * 0 ≠ 0)] with w hw
          by_cases h0 : w = 0
          · subst h0
            rw [chartCoeff_infty_zero]
            simp
          · rw [chartCoeff_infty_of_ne _ h0, sphereB_coe_coe]
            have h1 : w⁻¹ - b = (1 - b * w) / w := by
              field_simp
            rw [h1]
            field_simp
        refine AnalyticAt.congr ?_ hev
        exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow 2).inv
          (by simp)).neg
      | coe a =>
        have hab : a - b ≠ 0 := sub_ne_zero.2 fun h => hpq (by rw [h])
        have : chartCoeff (sphereB · b) (a : OnePoint ℂ) = fun z => ((z - b) ^ 2)⁻¹ :=
          funext fun z => chartCoeff_coe _ a z
        rw [this, extChartAt_coe_apply]
        exact ((analyticAt_id.sub analyticAt_const).pow 2).inv (pow_ne_zero 2 hab)
  · induction q using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      rw [extChartAt_infty_apply]
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [chartCoeff_infty_of_ne _ hw, sphereB_coe_infty, sub_zero, add_zero]
      ring
    | coe b =>
      refine ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun z => ?_⟩
      rw [chartCoeff_coe, sphereB_coe_coe, extChartAt_coe_apply, add_zero]

/-- The removable part of the Bergman kernel in the square-root charts, in terms of
`a = U(ζ/c)`, `b = U(ζ'/c)`. -/
def bergG (a b c : ℂ) : ℂ :=
  -(((a * b + 1) ^ 2 + (a + b) ^ 2) * a ^ 2 * b ^ 2) /
    (c ^ 2 * (a + b) ^ 2 * (a * b + 1) ^ 2 * (a ^ 2 + 1) * (b ^ 2 + 1))

theorem analyticAt_bergG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A B C : E → ℂ}
    {x : E} (hA : AnalyticAt ℂ A x) (hB : AnalyticAt ℂ B x) (hC : AnalyticAt ℂ C x)
    (hA1 : A x = 1) (hB1 : B x = 1) (hC0 : C x ≠ 0) :
    AnalyticAt ℂ (fun u => bergG (A u) (B u) (C u)) x := by
  unfold bergG
  refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
  rw [hA1, hB1]
  norm_num
  exact hC0

/-- `dz dz'/(z - z')²` read in the chart `ζ = c(u - 1/u)`, `z = εu²`, is
`dζ dζ'/(ζ - ζ')² + bergG(u, u', c) dζ dζ'`. -/
theorem bergman_identity (a b c ε z w : ℂ) (hε : ε ^ 2 = 1) (hc : c ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hz : c * (a - a⁻¹) = z) (hw : c * (b - b⁻¹) = w) (hzw : z ≠ w)
    (hab : a + b ≠ 0) (habo : a * b + 1 ≠ 0) (ha1 : a ^ 2 + 1 ≠ 0) (hb1 : b ^ 2 + 1 ≠ 0) :
    ((ε * a ^ 2 - ε * b ^ 2) ^ 2)⁻¹ * (ε * (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹))) *
        (ε * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹))) =
      ((z - w) ^ 2)⁻¹ + bergG a b c := by
  subst hz hw
  have hab' : a - b ≠ 0 := by
    intro h
    apply hzw
    rw [sub_eq_zero.1 h]
  have hsq : a ^ 2 - b ^ 2 ≠ 0 := by
    have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [this]
    exact mul_ne_zero hab' hab
  have e1 : (ε * a ^ 2 - ε * b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 := by
    linear_combination (a ^ 2 - b ^ 2) ^ 2 * hε
  have e2 : c * (a - a⁻¹) - c * (b - b⁻¹) = c * (a - b) * (a * b + 1) / (a * b) := by
    field_simp
    ring
  rw [e1, e2]
  have e3 : ε * (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) * (ε * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)))
      = (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) * (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)) := by
    linear_combination (2 * a * (a ^ 2 / (a ^ 2 + 1) * c⁻¹)) *
      (2 * b * (b ^ 2 / (b ^ 2 + 1) * c⁻¹)) * hε
  rw [mul_assoc, e3]
  unfold bergG
  field_simp
  ring

/-- `r = (v₀ - v₁)/4`, the half-distance of the branch values over `2`. -/
def gaussR (v : Fin 2 → ℂ) : ℂ := (v 0 - v 1) / 4

/-- `m = (v₀ + v₁)/2`, the midpoint of the branch values. -/
def gaussM (v : Fin 2 → ℂ) : ℂ := (v 0 + v 1) / 2

/-- The base: branch values with `(v₀ - v₁)/4` off the closed negative real axis (so that `√r`
is holomorphic in `v`); it contains `(2, -2)`. -/
def gaussBase : Set (Fin 2 → ℂ) := gaussR ⁻¹' slitPlane

theorem continuous_gaussR : Continuous gaussR := by
  unfold gaussR
  fun_prop

theorem analyticAt_gaussR (v : Fin 2 → ℂ) : AnalyticAt ℂ gaussR v := by
  have h0 : AnalyticAt ℂ (fun v : Fin 2 → ℂ => v 0) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt v
  have h1 : AnalyticAt ℂ (fun v : Fin 2 → ℂ => v 1) v :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt v
  exact (h0.sub h1).div_const

/-- `r` on the base, `1` (junk) off it. -/
def gaussR' (v : Fin 2 → ℂ) : ℂ := by
  classical exact if gaussR v ∈ slitPlane then gaussR v else 1

theorem gaussR'_mem (v : Fin 2 → ℂ) : gaussR' v ∈ slitPlane := by
  unfold gaussR'
  split_ifs with h
  · exact h
  · exact one_mem_slitPlane

theorem gaussR'_ne_zero (v : Fin 2 → ℂ) : gaussR' v ≠ 0 := slitPlane_ne_zero (gaussR'_mem v)

/-- The branch points `z = 1`, `z = -1`. -/
def epsB : Fin 2 → ℂ := ![1, -1]

/-- `c₀ = √r`, `c₁ = i√r`, so that `c_i² = ε_i r`. -/
def gaussC (r : ℂ) (i : Fin 2) : ℂ := ![1, I] i * rt r

theorem epsB_sq (i : Fin 2) : epsB i ^ 2 = 1 := by
  fin_cases i <;> simp [epsB]

theorem gaussC_sq (r : ℂ) (i : Fin 2) : gaussC r i ^ 2 = epsB i * r := by
  rw [gaussC, mul_pow, rt_sq]
  fin_cases i <;> simp [epsB]

theorem gaussC_ne_zero {r : ℂ} (hr : r ≠ 0) (i : Fin 2) : gaussC r i ≠ 0 :=
  mul_ne_zero (by fin_cases i <;> simp) (rt_ne_zero hr)

/-- The curve at `v`: `x_v = (v₀ + v₁)/2 + ((v₀ - v₁)/4)(z + 1/z)`, `y = (z - 1/z)/2`. -/
def gaussCurve (v : Fin 2 → ℂ) : ClassicalSpectralCurve (OnePoint ℂ) :=
  affineCurve gaussianClassicalCurve (gaussM v) (gaussR'_ne_zero v)

/-- The square-root chart of `x_v` at `z = ε_i`. -/
def gaussChart (v : Fin 2 → ℂ) (i : Fin 2) :
    SimpleBranchChart (gaussCurve v).x ((epsB i : ℂ) : OnePoint ℂ) :=
  gaussBranchChart (gaussM v) (epsB_sq i) (gaussC_ne_zero (gaussR'_ne_zero v) i) (gaussC_sq _ i)

theorem gaussChart_symm_apply (v : Fin 2 → ℂ) (i : Fin 2) (ζ : ℂ) :
    (gaussChart v i).chart.symm ζ =
      ((epsB i * bU (ζ / gaussC (gaussR' v) i) ^ 2 : ℂ) : OnePoint ℂ) := rfl

/-- The holomorphic dependence of the Bergman kernel on the branch values, in the square-root
charts: `B - dζ dζ'/(ζ - ζ')² = bergG(U(ζ/c), U(ζ'/c), c) dζ dζ'`, `c = c_i(v)`. -/
theorem gauss_analyticAt_bergman (v₀ : Fin 2 → ℂ) (hv₀ : v₀ ∈ gaussBase) (i : Fin 2) :
    ∃ h : (Fin 2 → ℂ) × ℂ × ℂ → ℂ, AnalyticAt ℂ h (v₀, 0, 0) ∧
      ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), u.2.1 ≠ u.2.2 →
        sphereB ((gaussChart u.1 i).chart.symm u.2.1) ((gaussChart u.1 i).chart.symm u.2.2) *
            deriv (fun w => extChartAt 𝓘(ℂ) ((gaussChart u.1 i).chart.symm u.2.1)
              ((gaussChart u.1 i).chart.symm w)) u.2.1 *
            deriv (fun w => extChartAt 𝓘(ℂ) ((gaussChart u.1 i).chart.symm u.2.2)
              ((gaussChart u.1 i).chart.symm w)) u.2.2 =
          ((u.2.1 - u.2.2) ^ 2)⁻¹ + h u := by
  have hr0 : gaussR v₀ ∈ slitPlane := hv₀
  have hcA : AnalyticAt ℂ (fun v => gaussC (gaussR v) i) v₀ :=
    analyticAt_const.mul ((analyticAt_gaussR v₀).cpow analyticAt_const hr0)
  have hc0 : gaussC (gaussR v₀) i ≠ 0 := gaussC_ne_zero (slitPlane_ne_zero hr0) i
  have hcA'' : AnalyticAt ℂ ((fun v => gaussC (gaussR v) i) ∘
      (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.1)) (v₀, 0, 0) := hcA.comp analyticAt_fst
  have hcA' : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => gaussC (gaussR u.1) i)
      (v₀, 0, 0) := hcA''
  have hsA : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.2.1 / gaussC (gaussR u.1) i)
      (v₀, 0, 0) := (analyticAt_fst.comp analyticAt_snd).div hcA' hc0
  have hsB : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => u.2.2 / gaussC (gaussR u.1) i)
      (v₀, 0, 0) := (analyticAt_snd.comp analyticAt_snd).div hcA' hc0
  have h0 : (1 : ℂ) + 0 ^ 2 / 4 ∈ slitPlane := by simp
  have hA : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => bU (u.2.1 / gaussC (gaussR u.1) i))
      (v₀, 0, 0) := (analyticAt_bU h0).comp_of_eq hsA (by simp)
  have hB : AnalyticAt ℂ (fun u : (Fin 2 → ℂ) × ℂ × ℂ => bU (u.2.2 / gaussC (gaussR u.1) i))
      (v₀, 0, 0) := (analyticAt_bU h0).comp_of_eq hsB (by simp)
  have hA1 : bU ((0 : ℂ) / gaussC (gaussR v₀) i) = 1 := by rw [zero_div, bU_zero]
  refine ⟨fun u => bergG (bU (u.2.1 / gaussC (gaussR u.1) i))
    (bU (u.2.2 / gaussC (gaussR u.1) i)) (gaussC (gaussR u.1) i),
    analyticAt_bergG hA hB hcA' hA1 hA1 hc0, ?_⟩
  have hbase : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), u.1 ∈ gaussBase :=
    continuousAt_fst.preimage_mem_nhds
      ((isOpen_slitPlane.preimage continuous_gaussR).mem_nhds hv₀)
  have hs1 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), ‖u.2.1 / gaussC (gaussR u.1) i‖ < 1 :=
    hsA.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  have hs2 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)), ‖u.2.2 / gaussC (gaussR u.1) i‖ < 1 :=
    hsB.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  have h4 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)),
      bU (u.2.1 / gaussC (gaussR u.1) i) * bU (u.2.2 / gaussC (gaussR u.1) i) + 1 ≠ 0 :=
    ((hA.mul hB).add analyticAt_const).continuousAt.eventually_ne (by
      show bU ((0 : ℂ) / gaussC (gaussR v₀) i) * bU ((0 : ℂ) / gaussC (gaussR v₀) i) + 1 ≠ 0
      rw [hA1]
      norm_num)
  have h5 : ∀ᶠ u in 𝓝 (v₀, (0 : ℂ), (0 : ℂ)),
      bU (u.2.1 / gaussC (gaussR u.1) i) + bU (u.2.2 / gaussC (gaussR u.1) i) ≠ 0 :=
    (hA.add hB).continuousAt.eventually_ne (by
      show bU ((0 : ℂ) / gaussC (gaussR v₀) i) + bU ((0 : ℂ) / gaussC (gaussR v₀) i) ≠ 0
      rw [hA1]
      norm_num)
  filter_upwards [hbase, hs1, hs2, h4, h5] with u hu hu1 hu2 hu4 hu5 hne
  simp only [gaussChart_symm_apply, extChartAt_coe_coe]
  have hr' : gaussR' u.1 = gaussR u.1 := if_pos hu
  rw [hr', sphereB_coe_coe,
    (hasDerivAt_branchInv (epsB i) _ (one_add_sq_mem_slitPlane hu1)).deriv,
    (hasDerivAt_branchInv (epsB i) _ (one_add_sq_mem_slitPlane hu2)).deriv]
  have hc : gaussC (gaussR u.1) i ≠ 0 := gaussC_ne_zero (slitPlane_ne_zero hu) i
  exact bergman_identity _ _ _ _ _ _ (epsB_sq i) hc (bU_ne_zero _) (bU_ne_zero _)
    (by rw [bU_sub_inv, mul_div_cancel₀ _ hc]) (by rw [bU_sub_inv, mul_div_cancel₀ _ hc]) hne
    hu5 hu4 (bU_sq_add_one_ne_zero (one_add_sq_mem_slitPlane hu1))
    (bU_sq_add_one_ne_zero (one_add_sq_mem_slitPlane hu2))

/-- The Gaussian family of Eynard–Orantin §3.1.11
(Eq. (3-39)) over the branch values `v = (v₀, v₁)`: on the Riemann sphere `ℂP¹` (genus `0`, so no
`A`-cycles), `x_v = (v₀ + v₁)/2 + ((v₀ - v₁)/4)(z + 1/z)`, `y = (z - 1/z)/2`, the two simple
branch points `z = ±1` with `x_v(±1) = v₀, v₁`, their square-root charts
`ζ = c(√(±z) - 1/√(±z))` (`c = √r`, `i√r`, `r = (v₀ - v₁)/4`), and the sphere's Bergman kernel
`dz dz'/(z - z')²`, whose regular part `bergG` in those charts is jointly analytic in `(v, ζ, ζ')`.
Base: `(v₀ - v₁)/4` off the closed negative real axis (contains `(2, -2)`, the Gaussian curve
`y² = x²/4 - 1`). Non-degenerate: `n = 2` branch values varying over an open set of `ℂ²`. -/
def gaussianFamily : BranchValueFamily 2 0 (fun _ : Fin 2 → ℂ => OnePoint ℂ) where
  base := gaussBase
  isOpen_base := isOpen_slitPlane.preimage continuous_gaussR
  curve := gaussCurve
  cycles := fun _ =>
    { cycleA := Fin.elim0
      continuous_cycleA := fun i => i.elim0
      contMDiffOn_cycleA := fun i => i.elim0
      cycleA_zero := fun i => i.elim0
      form := Fin.elim0
      isFirstKind_form := fun i => i.elim0
      exists_eventuallyEq_sum_of_isFirstKind := fun η hη => ⟨Fin.elim0, by
        simpa only [Fin.sum_univ_zero] using eventually_eq_zero_of_isFirstKind η hη⟩
      integralAlong_cycleA := fun i => i.elim0 }
  bergman := fun _ => sphereB
  isBergmanKernel := fun _ _ => isBergmanKernel_sphereB
  branchPoint := fun _ i => ((epsB i : ℂ) : OnePoint ℂ)
  injective_branchPoint := fun _ _ i j h => by
    rw [OnePoint.coe_eq_coe] at h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [epsB] at h)
  isBranchPoint_iff := fun v _ p => by
    show IsBranchPoint (fun q => gaussM v + gaussR' v * gX q) p ↔ _
    rw [isBranchPoint_const_add_mul_iff gX _ (gaussR'_ne_zero v), isBranchPoint_gX_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  branchChart := gaussChart
  x_branchPoint := fun v hv i => by
    show gaussM v + gaussR' v * gX (epsB i : ℂ) = v i
    rw [gaussR', if_pos (show gaussR v ∈ slitPlane from hv), gX_coe]
    fin_cases i <;> simp [gaussM, gaussR, epsB] <;> ring
  analyticAt_bergman := gauss_analyticAt_bergman

/-- `(2, -2)` lies in the base (the Gaussian curve `y² = x²/4 - 1`). -/
theorem gaussianFamily_mem_base : ![(2 : ℂ), -2] ∈ gaussianFamily.base := by
  show gaussR ![(2 : ℂ), -2] ∈ slitPlane
  rw [gaussR]
  norm_num

/-- At `v`, the branch values of the curve are `v₀` and `v₁`. -/
theorem gaussianFamily_x_branchPoint (v : Fin 2 → ℂ) (hv : v ∈ gaussianFamily.base)
    (i : Fin 2) : (gaussianFamily.curve v).x (gaussianFamily.branchPoint v i) = v i :=
  gaussianFamily.x_branchPoint v hv i

end QT.Witnesses.Analysis.Complex.TopologicalRecursion.BergmanKernel
