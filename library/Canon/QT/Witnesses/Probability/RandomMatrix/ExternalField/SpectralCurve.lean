import Canon.Probability.RandomMatrix.ExternalField.SpectralCurve
import Canon.Probability.RandomMatrix.ExternalField.SpectralCurve.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section

open Complex Filter Topology Manifold OnePoint

namespace QT.Witnesses.Probability.RandomMatrix.ExternalField.SpectralCurve

open _root_.RandomMatrix.ExternalFieldModel.SpectralCurve.Sanity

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

example : CompactSpace (OnePoint ℂ) := inferInstance
example : ConnectedSpace (OnePoint ℂ) := inferInstance
example : T2Space (OnePoint ℂ) := inferInstance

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

/-- The degenerate spectral curve of the family `linearModel 0` (`V = 0`, `Λ̂ = 0`, every size).
It has `E^{(0)} = (0 - y) y = -y²` (the double line `y = 0`) and `Σ = ℂP¹`. The coordinate
`x = z` is the affine coordinate (meromorphic, with a simple pole at `∞`) and `y = 0`.

The finite points are the points of `ℂ`. They map bijectively onto the line `y = 0`, and
`(x, y)` is injective off `{∞}`. The curve is degenerate: it is non-reduced, `y` is constant,
there are no branch points and every filling fraction is `0`
(`fillingFraction_degenerateCurve`). A genuine curve needs the large-`N` limit of `E_M^ext` for a
family with non-constant `V'`. -/
def degenerateCurve :
    _root_.RandomMatrix.ExternalFieldModel.SpectralCurve (linearModel 0) (OnePoint ℂ) where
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

@[simp] theorem degenerateCurve_x_coe (a : ℂ) : degenerateCurve.x (a : OnePoint ℂ) = a := rfl

@[simp] theorem degenerateCurve_y (p : OnePoint ℂ) : degenerateCurve.y p = 0 := rfl

/-- Test (degeneracy): every filling fraction of the double line vanishes, `∮ y dx = 0`. -/
theorem fillingFraction_degenerateCurve (A : ℝ → OnePoint ℂ) :
    _root_.RandomMatrix.fillingFraction degenerateCurve.x degenerateCurve.y A = 0 := by
  simp [_root_.RandomMatrix.fillingFraction]

/-- `x` is a bijection from the finite points of `Σ` onto the line `y = 0`. -/
theorem degenerateCurve_x_injective : Function.Injective fun a : ℂ => degenerateCurve.x a :=
  fun _ _ h => h

section Gaussian

open _root_.RandomMatrix _root_.RandomMatrix.ExternalFieldModel

/-- `Σ_i λ_i² = Tr M² = Σ_{i,j} |M_ij|²` for a Hermitian matrix `M`. -/
theorem sum_eigenvalues_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    ∑ i, hA.eigenvalues i ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  have h1 : (A * A).trace = ∑ i, ((hA.eigenvalues i : ℂ)) ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [sq]
  have h2 : (A * A).trace = ∑ i, ∑ j, (Complex.normSq (A i j) : ℂ) := by
    have hAA : A * A = A * A.conjTranspose := by rw [hA.eq]
    rw [hAA]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact Complex.mul_conj _
  exact_mod_cast h1.symm.trans h2

/-- `|M_ij|²` in the coordinates `X` of `M`. -/
theorem normSq_hermitianOfCoords {n : ℕ} (X : Fin n → Fin n → ℝ) (i j : Fin n) :
    Complex.normSq ((hermitianOfCoords X).1 i j) =
      if i = j then X i i ^ 2 else X i j ^ 2 + X j i ^ 2 := by
  simp only [hermitianOfCoords, Matrix.of_apply]
  split_ifs with h1 h2 <;> simp [Complex.normSq_apply] <;> ring

/-- `Tr M² = Σ_{i,j} |M_ij|²` in the coordinates `X` of `M`. -/
def gaussExponent {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then X i i ^ 2 else X i j ^ 2 + X j i ^ 2

theorem continuous_gaussExponent (n : ℕ) : Continuous (gaussExponent (n := n)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by
    split_ifs <;> fun_prop

theorem sum_sq_le_gaussExponent {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, X i j ^ 2 ≤ gaussExponent X :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split_ifs with h
    · subst h; exact le_rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)

/-- The Gaussian weight is `e^{-(N/2) Tr M²}`, a positive real. -/
theorem weight_gaussian {n : ℕ} (X : Fin n → Fin n → ℝ) :
    (gaussian n).weight X = ((Real.exp (-((n : ℝ) / 2) * gaussExponent X) : ℝ) : ℂ) := by
  have h := sum_eigenvalues_sq (hermitianOfCoords X).2
  simp only [normSq_hermitianOfCoords] at h
  simp only [weight, gaussian, Matrix.mul_zero, Matrix.trace_zero, sub_zero, Complex.ofReal_exp]
  congr 1
  rw [gaussExponent, ← h]
  push_cast
  rw [← Finset.sum_div]
  ring

theorem integrable_exp_gaussExponent {n : ℕ} (hn : 0 < n) :
    MeasureTheory.Integrable fun X : Fin n → Fin n → ℝ =>
      Real.exp (-((n : ℝ) / 2) * gaussExponent X) := by
  have hc : (0 : ℝ) < n / 2 := by positivity
  have hg : MeasureTheory.Integrable fun X : Fin n → Fin n → ℝ =>
      ∏ i, ∏ j, Real.exp (-((n : ℝ) / 2) * X i j ^ 2) :=
    MeasureTheory.Integrable.fintype_prod (f := fun _ (r : Fin n → ℝ) =>
      ∏ j, Real.exp (-((n : ℝ) / 2) * r j ^ 2)) fun _ =>
      MeasureTheory.Integrable.fintype_prod (f := fun _ (t : ℝ) =>
        Real.exp (-((n : ℝ) / 2) * t ^ 2)) fun _ => integrable_exp_neg_mul_sq hc
  refine hg.mono' ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_gaussExponent n))).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun X => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp_rw [← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.2 ?_
  have := sum_sq_le_gaussExponent X
  nlinarith

/-- The Gaussian partition function of every size `N ≥ 1` is a positive real, so `≠ 0`. -/
theorem partitionFunction_gaussian_ne_zero {n : ℕ} (hn : 0 < n) :
    (gaussian n).partitionFunction ≠ 0 := by
  rw [partitionFunction]
  simp_rw [weight_gaussian]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact (MeasureTheory.integral_exp_pos (integrable_exp_gaussExponent hn)).ne'

/-- The expectation of a constant is that constant, when `Z ≠ 0`. -/
theorem expectation_eq_of_forall {n : ℕ} {m : ExternalFieldModel n}
    (hZ : m.partitionFunction ≠ 0) {f : Matrix (Fin n) (Fin n) ℂ → ℂ} {c : ℂ}
    (hf : ∀ M, f M = c) : m.expectation f = c := by
  simp only [expectation, hf, MeasureTheory.integral_const_mul]
  exact mul_div_cancel_right₀ c hZ

/-- `E_M^ext(x, y) = (x - y) y - 1` for the Gaussian model of every size `N ≥ 1`. -/
theorem spectralPolynomial_gaussian {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    (gaussian n).spectralPolynomial x y = (x - y) * y - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [spectralPolynomial, expectation_eq_of_forall (c := n) (partitionFunction_gaussian_ne_zero hn)]
  · simp [gaussian, hn']
  · intro M
    have hd : (Polynomial.C x - Polynomial.X : Polynomial ℂ).natDegree = 1 := by
      rw [← neg_sub, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
    simp [gaussian, sourceQuotient, divDiff, minpoly.zero, Finset.sum_range_succ, hd]

/-- The leading polynomial of the Gaussian family is `(x - y) y - 1`. -/
theorem isLeadingSpectralPolynomial_gaussian :
    IsLeadingSpectralPolynomial gaussian
      ((MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 1 - 1) := by
  intro x y
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [spectralPolynomial_gaussian hn]
  simp

end Gaussian

/-- The Joukowski map `z ↦ z + 1/z`. -/
def joukowski (z : ℂ) : ℂ := z + z⁻¹

/-- `w ↦ w⁻¹` (with `0⁻¹ = 0`) is not analytic at `0`: it has a pole there. -/
theorem not_analyticAt_inv_zero : ¬ AnalyticAt ℂ (fun w : ℂ => w⁻¹) 0 := by
  intro h
  have h1 : Tendsto (fun w : ℂ => w⁻¹ * w) (𝓝[≠] 0) (𝓝 ((0 : ℂ)⁻¹ * 0)) :=
    (h.continuousAt.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => w⁻¹ * w) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (inv_mul_cancel₀ hw).symm
  have h3 := tendsto_nhds_unique h1 h2
  simp at h3

/-- `z ↦ z + 1/z` is not analytic at `0`. -/
theorem not_analyticAt_joukowski_zero : ¬ AnalyticAt ℂ joukowski 0 := by
  intro h
  have h' : AnalyticAt ℂ (fun z : ℂ => joukowski z - z) 0 := h.sub analyticAt_id
  simp only [joukowski, add_sub_cancel_left] at h'
  exact not_analyticAt_inv_zero h'

/-- The leading polynomial `E^{(0)} = (x - y) y - 1` of the Gaussian family. -/
abbrev gaussianLeading : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 1 - 1

theorem eval_gaussianLeading (a b : ℂ) :
    MvPolynomial.eval ![a, b] gaussianLeading = (a - b) * b - 1 := by
  simp

theorem gaussianLeading_ne_zero : gaussianLeading ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval ![0, 0]) h
  rw [eval_gaussianLeading] at h0
  norm_num at h0

/-- The genuine spectral curve of the Gaussian family `gaussian` (`V(t) = t²/2`, `Λ̂ = 0`, every
size `N`). Here `E^{(0)}(x, y) = (x - y) y - 1`, i.e. `y (x - y) = 1`. For every size `N ≥ 1`,
`E_M^ext` is this polynomial (`spectralPolynomial_gaussian`), since the Gaussian integral `Z_N`
is a positive real (`partitionFunction_gaussian_ne_zero`).

The curve is `Σ = ℂP¹ = OnePoint ℂ`, of genus `0`, with `x = z + 1/z` and `y = z`. The function
`x` has simple poles at `0` and `∞` and branch points `z = ±1` over `x = ±2`: this is the Wigner
semicircle curve, with cut `[-2, 2]`. The function `y` has a simple pole at `∞`. The finite
points are `ℂ ∖ {0}`, mapped by `z ↦ (z + 1/z, z)` bijectively onto `y (x - y) = 1`.

The Kontsevich curve (E–O (10-72)) cannot be realised here. Its integral
`e^{-N Tr(M³/3 - M Λ)}` diverges, so `Z = 0` and `E_M^ext = (x² - y) S(y)` is reducible. -/
def gaussianCurve :
    _root_.RandomMatrix.ExternalFieldModel.SpectralCurve
      _root_.RandomMatrix.ExternalFieldModel.gaussian (OnePoint ℂ) where
  E₀ := gaussianLeading
  isLeading := isLeadingSpectralPolynomial_gaussian
  E₀_ne_zero := gaussianLeading_ne_zero
  x := joukowski ∘ affine
  y := affine
  meromorphicAt_x p := by
    rw [Function.comp_assoc]
    by_cases h : p = ∞
    · subst h
      rw [affine_comp_extChartAt_symm_infty]
      have hi : MeromorphicAt (fun w : ℂ => w⁻¹) (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞) :=
        (MeromorphicAt.id _).inv
      exact hi.add hi.inv
    · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
      rw [affine_comp_extChartAt_symm_coe]
      exact (MeromorphicAt.id _).add (MeromorphicAt.id _).inv
  meromorphicAt_y p := by
    by_cases h : p = ∞
    · subst h
      rw [affine_comp_extChartAt_symm_infty]
      exact (MeromorphicAt.id _).inv
    · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
      rw [affine_comp_extChartAt_symm_coe]
      exact MeromorphicAt.id _
  eval_E₀ p hx hy := by
    by_cases h : p = ∞
    · subst h
      rw [affine_comp_extChartAt_symm_infty] at hy
      exact absurd hy not_analyticAt_inv_zero
    · obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 h
      by_cases ha : a = 0
      · subst ha
        rw [Function.comp_assoc, affine_comp_extChartAt_symm_coe] at hx
        exact absurd hx not_analyticAt_joukowski_zero
      · rw [eval_gaussianLeading]
        simp only [Function.comp_apply, affine_coe, joukowski, add_sub_cancel_left,
          inv_mul_cancel₀ ha, sub_self]
  exists_eq_of_eval_eq_zero a b hab := by
    rw [eval_gaussianLeading] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      norm_num at hab
    have hab' : a - b = b⁻¹ := eq_inv_of_mul_eq_one_left (sub_eq_zero.1 hab)
    refine ⟨(b : OnePoint ℂ), ?_, ?_, ?_, rfl⟩
    · rw [Function.comp_assoc, affine_comp_extChartAt_symm_coe]
      exact analyticAt_id.add (analyticAt_inv hb)
    · rw [affine_comp_extChartAt_symm_coe]
      exact analyticAt_id
    · simp only [Function.comp_apply, affine_coe, joukowski]
      rw [← hab', add_sub_cancel]
  exists_finite_injOn := by
    refine ⟨{∞}, Set.finite_singleton _, fun p hp q hq hpq => ?_⟩
    obtain ⟨a, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hp)
    obtain ⟨b, rfl⟩ := ne_infty_iff_exists.1 (Set.mem_compl_singleton_iff.1 hq)
    exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) (congrArg Prod.snd hpq)

/-- `x = z + 1/z` and `y = z` on the finite points, and `y (x - y) = 1` there. -/
theorem gaussianCurve_mul (a : ℂ) (ha : a ≠ 0) :
    gaussianCurve.y a * (gaussianCurve.x a - gaussianCurve.y a) = 1 := by
  change a * (a + a⁻¹ - a) = 1
  rw [add_sub_cancel_left, mul_inv_cancel₀ ha]

/-- Test (non-degeneracy): `y` is not constant on the curve, unlike the double line. -/
theorem gaussianCurve_y_injective : Function.Injective fun a : ℂ => gaussianCurve.y a :=
  fun _ _ h => h

end QT.Witnesses.Probability.RandomMatrix.ExternalField.SpectralCurve
