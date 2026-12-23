import Canon.Probability.RandomMatrix.ExternalField.TopologicalRecursion
import Canon.Probability.RandomMatrix.ExternalField.TopologicalRecursion.Sanity
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Complex Filter Topology Manifold OnePoint Polynomial

namespace QT.Witnesses.Probability.RandomMatrix.ExternalField.TopologicalRecursion

open _root_.RandomMatrix _root_.RandomMatrix.ExternalFieldModel

/-- The size-`n` model with `V(t) = c t` and source `Λ̂ = 0`. -/
def linearModel (c : ℂ) (n : ℕ) : ExternalFieldModel n where
  source := 0
  source_isHermitian := Matrix.isHermitian_zero
  numer := C c
  denom := 1
  denom_ne_zero := one_ne_zero
  numer_denom_coprime := isCoprime_one_right
  potential t := c * t
  hasDerivAt_potential t _ := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul c

/-- `E_M^ext(x, y) = (c - y) y` for the linear model of every size `n ≥ 1`. -/
theorem spectralPolynomial_linearModel (c : ℂ) {n : ℕ} (hn : 1 ≤ n) (x y : ℂ) :
    (linearModel c n).spectralPolynomial x y = (c - y) * y := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [spectralPolynomial, linearModel, divDiff, expectation]

/-- The leading polynomial of the linear family is `(c - y) y`. -/
theorem isLeadingSpectralPolynomial_linearModel (c : ℂ) :
    IsLeadingSpectralPolynomial (linearModel c)
      ((MvPolynomial.C c - MvPolynomial.X 1) * MvPolynomial.X 1) := by
  intro x y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [spectralPolynomial_linearModel c hn]
  simp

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

theorem affineChart_target : affineChart.target = Set.univ := rfl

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

theorem invChart_target : invChart.target = Set.univ := rfl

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

/-- `E^{(0)} = (0 - y) y = -y² ≠ 0`. -/
theorem leading_ne_zero :
    ((MvPolynomial.C (0 : ℂ) - MvPolynomial.X 1) * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  rw [MvPolynomial.C_0, zero_sub, neg_mul, neg_ne_zero]
  exact mul_ne_zero (MvPolynomial.X_ne_zero 1) (MvPolynomial.X_ne_zero 1)

/-- In the affine chart at a finite point, `x = z` reads as the identity. -/
theorem affine_comp_extChartAt_symm_coe (a : ℂ) :
    affine ∘ (extChartAt 𝓘(ℂ) (a : OnePoint ℂ)).symm = id :=
  funext fun _ => rfl

/-- In the chart `w = 1/z` at `∞`, `x = z` reads as `w ↦ w⁻¹`: a simple pole at `∞`. -/
theorem affine_comp_extChartAt_symm_infty :
    affine ∘ (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ)).symm = fun w : ℂ => w⁻¹ := by
  funext w
  show affine (invCoordSymm w) = w⁻¹
  by_cases hw : w = 0
  · rw [hw, invCoordSymm_zero, affine_infty, inv_zero]
  · rw [invCoordSymm_of_ne hw, affine_coe]

/-- The DEGENERATE spectral curve of the family `linearModel 0` (`V = 0`, `Λ̂ = 0`, every size):
`E^{(0)} = (0 - y) y = -y²` (the double line `y = 0`), `Σ = ℂP¹`, `x = z` the affine coordinate
(meromorphic, a simple pole at `∞`), `y = 0`. The same curve as `degenerateCurve` of the witness
module of `…ExternalField.SpectralCurve`, reproduced because nothing imports that module. It is
a degenerate spectral curve (non-reduced, `y` constant) and carries NO sheet points
(`isEmpty_sheetPoints_degenerateCurve`); it is a witness of nothing in this module. -/
def degenerateCurve : SpectralCurve (linearModel 0) (OnePoint ℂ) where
  E₀ := (MvPolynomial.C 0 - MvPolynomial.X 1) * MvPolynomial.X 1
  isLeading := isLeadingSpectralPolynomial_linearModel 0
  E₀_ne_zero := leading_ne_zero
  x := affine
  y _ := 0
  meromorphicAt_x p := by
    by_cases h : p = ∞
    · subst h
      rw [affine_comp_extChartAt_symm_infty]
      exact (MeromorphicAt.id _).inv
    · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
      rw [affine_comp_extChartAt_symm_coe]
      exact MeromorphicAt.id _
  meromorphicAt_y p := MeromorphicAt.const 0 _
  eval_E₀ p _ _ := by simp
  exists_eq_of_eval_eq_zero a b hb := by
    have hb' : b = 0 := by simpa using hb
    refine ⟨(a : OnePoint ℂ), ?_, analyticAt_const, rfl, hb'.symm⟩
    rw [affine_comp_extChartAt_symm_coe]
    exact analyticAt_id
  exists_finite_injOn := by
    refine ⟨{∞}, Set.finite_singleton _, fun p hp q hq hpq => ?_⟩
    obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq)
    exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) (congrArg Prod.fst hpq)

@[simp] theorem degenerateCurve_x : degenerateCurve.x = affine := rfl

@[simp] theorem degenerateCurve_x_coe (a : ℂ) : degenerateCurve.x (a : OnePoint ℂ) = a := rfl

@[simp] theorem degenerateCurve_y (p : OnePoint ℂ) : degenerateCurve.y p = 0 := rfl

theorem degenerateCurve_E₀ :
    degenerateCurve.E₀ = (MvPolynomial.C 0 - MvPolynomial.X 1) * MvPolynomial.X 1 := rfl

theorem extChartAt_infty_apply : extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞ = 0 := rfl

/-- `w ↦ w⁻¹` is not holomorphic at `0`: it is not even continuous there. -/
theorem not_analyticAt_inv_zero : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹) 0 := fun h =>
  (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ)).not_tendsto (Metric.disjoint_cobounded_nhds _)
    (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- The finite points of `x = z` are the points of `ℂ`: `∞` is a pole. -/
theorem ne_infty_of_analyticAt {q : OnePoint ℂ}
    (hq : AnalyticAt ℂ (degenerateCurve.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q)) :
    q ≠ ∞ := by
  rintro rfl
  rw [degenerateCurve_x, affine_comp_extChartAt_symm_infty, extChartAt_infty_apply] at hq
  exact not_analyticAt_inv_zero hq

/-- `x = z` is injective on the finite points: the double line has a single `x`-sheet. -/
theorem injOn_x_finite : Set.InjOn degenerateCurve.x
    {q | AnalyticAt ℂ (degenerateCurve.x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q)} := by
  intro q hq q' hq' h
  obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 (ne_infty_of_analyticAt hq)
  obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 (ne_infty_of_analyticAt hq')
  rw [degenerateCurve_x_coe, degenerateCurve_x_coe] at h
  rw [h]

/-- `deg_y E^{(0)} = 2`: the structure `SheetPoints` asks for two sheets. -/
theorem degreeOf_E₀ : MvPolynomial.degreeOf 1 degenerateCurve.E₀ = 2 := by
  have hE : degenerateCurve.E₀ =
      MvPolynomial.C (-1) * MvPolynomial.X 1 * MvPolynomial.X 1 := by
    rw [degenerateCurve_E₀, MvPolynomial.C_0, zero_sub, map_neg, MvPolynomial.C_1, neg_one_mul]
  have hC : (MvPolynomial.C (-1) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by simp
  have hCX : (MvPolynomial.C (-1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    mul_ne_zero hC (MvPolynomial.X_ne_zero 1)
  rw [hE, (MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff 1 _).2 hCX,
    (MvPolynomial.degreeOf_mul_X_eq_degreeOf_add_one_iff 1 _).2 hC, MvPolynomial.degreeOf_C]

open _root_.RandomMatrix.ExternalFieldModel.TopologicalRecursion.Sanity.Curve in
theorem isEmpty_sheetPoints_degenerateCurve (s : ℕ) (p : OnePoint ℂ) :
    IsEmpty (degenerateCurve.SheetPoints s p) :=
  isEmpty_sheetPoints_of_injOn degenerateCurve injOn_x_finite (le_of_eq degreeOf_E₀.symm)

end QT.Witnesses.Probability.RandomMatrix.ExternalField.TopologicalRecursion
