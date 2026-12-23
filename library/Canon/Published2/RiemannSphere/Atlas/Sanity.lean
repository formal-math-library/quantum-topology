import Canon.Published2.RiemannSphere.Atlas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Tests for the standard atlas of the Riemann sphere

The two coordinates have the expected domains and values, and change into each other by
`w ↦ 1 / w`, so they are the charts of a Riemann surface.  Under the stereographic projection of the
unit sphere of `ℝ³` from its north pole the coordinate `z` is `(x + i y) / (1 - t)` and the
coordinate `1 / z` is `(x - i y) / (1 + t)`.
-/

noncomputable section

namespace Published2.RiemannSphere.Sanity

open Set OnePoint Filter Topology Metric Complex
open scoped Manifold

/-- The coordinate `z` of the number `z` is `z`. -/
theorem coordinate_coe (z : ℂ) : coordinate (z : OnePoint ℂ) = z := rfl

/-- The coordinate `z` is defined at every point but `∞` and takes every value. -/
theorem coordinate_source_target : coordinate.source = {∞}ᶜ ∧ coordinate.target = univ :=
  ⟨rfl, rfl⟩

/-- The coordinate `1 / z` of a number `z ≠ 0` is its inverse: `z · (1 / z) = 1`. -/
theorem mul_coordinateAtInfinity_coe {z : ℂ} (hz : z ≠ 0) :
    z * coordinateAtInfinity (z : OnePoint ℂ) = 1 :=
  mul_one_div_cancel hz

/-- The coordinate `1 / z` vanishes at `∞`, and only there. -/
theorem coordinateAtInfinity_eq_zero_iff {x : OnePoint ℂ} (hx : x ∈ coordinateAtInfinity.source) :
    coordinateAtInfinity x = 0 ↔ x = ∞ := by
  refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  have := coordinateAtInfinity.left_inv hx
  rw [h] at this
  rw [← this]
  exact if_pos rfl

/-- The coordinate `1 / z` is defined at every point but `0` and takes every value. -/
theorem coordinateAtInfinity_source_target :
    coordinateAtInfinity.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ ∧ coordinateAtInfinity.target = univ :=
  ⟨rfl, rfl⟩

/-- The two charts cover the sphere, and neither does so alone. -/
theorem source_union_source : coordinate.source ∪ coordinateAtInfinity.source = univ ∧
    coordinate.source ≠ univ ∧ coordinateAtInfinity.source ≠ univ := by
  refine ⟨eq_univ_of_forall fun x => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hx : x = ∞
    · exact Or.inr (by rw [hx]; exact infty_ne_coe 0)
    · exact Or.inl hx
  · exact (h.symm.subset (mem_univ ∞)) rfl
  · exact (h.symm.subset (mem_univ ((0 : ℂ) : OnePoint ℂ))) rfl

open Canon.Models.RiemannSphereOnePoint in
/-- On their domains the coordinates are the two charts of the library's model of the sphere. -/
theorem eqOnSource_model : coordinate ≈ chartZero ∧ coordinateAtInfinity ≈ chartInfty := by
  refine ⟨⟨by rw [chartZero_source, ← compl_infty]; rfl, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩⟩
  · induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z => exact (chartZero_coe z).symm
  · ext x
    induction x using OnePoint.rec with
    | infty => simp [chartInfty_source, coordinateAtInfinity]
    | coe z =>
      by_cases hz : z = 0 <;> simp [chartInfty_source, coordinateAtInfinity, sphereInv_coe, hz]
  · induction x using OnePoint.rec with
    | infty => simp [chartInfty_apply, coordinateAtInfinity]
    | coe z =>
      have hz : z ≠ 0 := fun h => hx (congrArg _ h)
      simp [chartInfty_apply, coordinateAtInfinity, sphereInv_coe, hz]

/-- The coordinate `z` at a point with coordinate `w = 1 / z` at infinity is `1 / w`. -/
theorem coordinate_symm_infinity {w : ℂ} (hw : w ≠ 0) :
    coordinate (coordinateAtInfinity.symm w) = w⁻¹ := by
  have : coordinateAtInfinity.symm w = ((1 / w : ℂ) : OnePoint ℂ) := if_neg hw
  rw [this, one_div]
  rfl

/-- The coordinate `1 / z` at the point `z = w` is `1 / w`. -/
theorem coordinateAtInfinity_symm (w : ℂ) :
    coordinateAtInfinity (coordinate.symm w) = w⁻¹ := one_div w

/-- The differential `dz` has a pole of order two at infinity: `dz = -(1 / w²) dw` for
`w = 1 / z`. -/
theorem hasDerivAt_change {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun w => coordinate (coordinateAtInfinity.symm w)) (-(w ^ 2)⁻¹) w := by
  refine (hasDerivAt_inv hw).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  exact coordinate_symm_infinity hv

/-- The two coordinates as the charts of the sphere. -/
@[reducible] def complexCharts : ChartedSpace ℂ (OnePoint ℂ) where
  atlas := {coordinate, coordinateAtInfinity}
  chartAt x := x.elim coordinateAtInfinity fun _ => coordinate
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact coe_ne_infty z
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

open scoped ContDiff in
/-- The two coordinates are the charts of a Riemann surface. -/
theorem exists_riemannSurface : ∃ C : ChartedSpace ℂ (OnePoint ℂ),
    C.atlas = {coordinate, coordinateAtInfinity} ∧ RiemannSurface (OnePoint ℂ) := by
  let _ := complexCharts
  have hinv : ContDiffOn ℂ ω (fun w : ℂ => w⁻¹) {0}ᶜ := contDiffOn_inv ℂ
  have hm : IsManifold 𝓘(ℂ) ω (OnePoint ℂ) := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω (OnePoint ℂ) fun e e' he he' => ?_
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id, range_id, inter_univ]
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl
    · exact contDiffOn_id.congr fun w _ => rfl
    · refine hinv.congr_mono (fun w _ => coordinateAtInfinity_symm w) ?_
      rintro w ⟨-, hw⟩ rfl
      exact hw rfl
    · have h0 : ∀ w ∈ (coordinateAtInfinity.symm ≫ₕ coordinate).source, w ≠ 0 := by
        rintro w ⟨-, hw⟩ rfl
        exact hw (if_pos rfl)
      exact hinv.congr_mono (fun w hw => coordinate_symm_infinity (h0 w hw)) h0
    · exact contDiffOn_id.congr fun w _ => coordinateAtInfinity.right_inv (mem_univ w)
  exact ⟨complexCharts, rfl, { toIsManifold := hm, toT2Space := inferInstance }⟩

/-- The point `x + i y` has the real coordinates `(x, y)`. -/
theorem finiteChart_mk (x y : ℝ) : finiteChart ((⟨x, y⟩ : ℂ) : OnePoint ℂ) = !₂[x, y] := by
  ext i
  fin_cases i <;> simp [finiteChart, coordinate, Complex.orthonormalBasisOneI_repr_apply]

/-- At infinity the point `x + i y ≠ 0` has the real coordinates `(x, -y) / (x² + y²)`. -/
theorem infiniteChart_mk (x y : ℝ) : infiniteChart ((⟨x, y⟩ : ℂ) : OnePoint ℂ) =
    !₂[x / (x ^ 2 + y ^ 2), -y / (x ^ 2 + y ^ 2)] := by
  ext i
  fin_cases i <;> simp [infiniteChart, coordinateAtInfinity,
    Complex.orthonormalBasisOneI_repr_apply, Complex.inv_re, Complex.inv_im, Complex.normSq_mk, sq]

theorem infiniteChart_infty : infiniteChart ∞ = 0 := by
  simp [infiniteChart, coordinateAtInfinity]

theorem real_source_target : finiteChart.source = {∞}ᶜ ∧ finiteChart.target = univ ∧
    infiniteChart.source = {((0 : ℂ) : OnePoint ℂ)}ᶜ ∧ infiniteChart.target = univ := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp [finiteChart, coordinate]
  · simp [infiniteChart, coordinateAtInfinity]

/-- The two real charts as the charts of the sphere. -/
@[reducible] def realCharts : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (OnePoint ℂ) where
  atlas := {finiteChart, infiniteChart}
  chartAt x := x.elim infiniteChart fun _ => finiteChart
  mem_chart_source x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact coe_ne_infty z
  chart_mem_atlas x := by
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z => exact Or.inl rfl

open scoped ContDiff in
/-- The two real charts are the charts of an analytic surface. -/
theorem exists_realSurface : ∃ C : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (OnePoint ℂ),
    C.atlas = {finiteChart, infiniteChart} ∧ IsManifold (𝓡 2) ω (OnePoint ℂ) := by
  let _ := realCharts
  let L := Complex.orthonormalBasisOneI.repr
  have hinv : ContDiffOn ℝ ω (fun p => L (L.symm p)⁻¹) {0}ᶜ := by
    refine L.contDiff.comp_contDiffOn (((contDiffOn_inv ℂ).restrict_scalars ℝ).comp
      L.symm.contDiff.contDiffOn fun p hp => ?_)
    simpa using hp
  refine ⟨realCharts, rfl, isManifold_of_contDiffOn (𝓡 2) ω (OnePoint ℂ) fun e e' he he' => ?_⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id, range_id, inter_univ]
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id.congr fun w _ => L.apply_symm_apply w
  · refine hinv.congr_mono (fun p _ => congrArg L (coordinateAtInfinity_symm (L.symm p))) ?_
    rintro p ⟨-, hp⟩ rfl
    exact hp (congrArg _ (map_zero L.symm))
  · have h0 : ∀ p ∈ (infiniteChart.symm ≫ₕ finiteChart).source, p ≠ 0 := by
      rintro p ⟨-, hp⟩ rfl
      exact hp (if_pos (map_zero L.symm))
    exact hinv.congr_mono (fun p hp => congrArg L (coordinate_symm_infinity
      ((map_ne_zero_iff L.symm L.symm.injective).2 (h0 p hp)))) h0
  · exact contDiffOn_id.congr fun p _ => infiniteChart.right_inv
      (by simp [infiniteChart, coordinateAtInfinity])

/-- The change from the real chart of the finite points to that at infinity preserves the
orientation of the plane. -/
theorem det_change_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    0 < (fderiv ℝ (fun p => infiniteChart (finiteChart.symm p)) p).det := by
  let L := Complex.orthonormalBasisOneI.repr
  let c := -(L.symm p ^ 2)⁻¹
  have h0 : L.symm p ≠ 0 := (map_ne_zero_iff L.symm L.symm.injective).2 hp
  have hf : (fun p => infiniteChart (finiteChart.symm p)) = L ∘ (fun w => w⁻¹) ∘ L.symm := by
    funext p
    exact congrArg L (one_div (L.symm p))
  have h1 : HasFDerivAt (fun w : ℂ => w⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ) (L.symm p) :=
    ((hasDerivAt_inv h0).hasFDerivAt).restrictScalars ℝ
  have h2 := L.toContinuousLinearEquiv.hasFDerivAt.comp p
    (h1.comp p L.symm.toContinuousLinearEquiv.hasFDerivAt)
  let T : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).toLinearMap
  have h3 : LinearMap.det T = normSq c := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    congr 1
    ext x
    simp [T, mul_comm]
  rw [hf, show fderiv ℝ (L ∘ (fun w => w⁻¹) ∘ L.symm) p = _ from h2.fderiv]
  refine (normSq_pos.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 h0)))).trans_eq ?_
  exact h3.symm.trans (LinearMap.det_conj T L.toLinearEquiv).symm

/-- The point of the unit sphere of `ℝ³` on the line from the north pole to the point `w` of the
plane. -/
def overPlane (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + ‖w‖ ^ 2)⁻¹ • !₂[2 * w.re, 2 * w.im, ‖w‖ ^ 2 - 1]

/-- The point over the plane is on the unit sphere. -/
theorem norm_overPlane (w : ℂ) : ‖overPlane w‖ = 1 := by
  have h0 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [overPlane, norm_smul, EuclideanSpace.norm_eq, Real.norm_of_nonneg (by positivity),
    inv_mul_eq_one₀ h0.ne', eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) h0.le]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  rw [h1]
  ring

/-- The north pole `(0, 0, 1)`. -/
def north : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

theorem dist_overPlane_north (w : ℂ) : dist (overPlane w) north ^ 2 = 4 * (1 + ‖w‖ ^ 2)⁻¹ := by
  have h0 : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, overPlane, north]
  simp
  field_simp
  rw [h1]
  ring

/-- The inverse of the stereographic projection, from the Riemann sphere to the unit sphere. -/
def toSphere (x : OnePoint ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  x.elim ⟨north, by simp [north, EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩ fun w =>
    ⟨overPlane w, by simp [norm_overPlane]⟩

theorem continuous_toSphere : Continuous toSphere := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun w : ℂ => 4 * (1 + ‖w‖ ^ 2)⁻¹) (coclosedCompact ℂ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact, ← mul_zero (4 : ℝ)]
      refine (tendsto_inv_atTop_zero.comp ?_).const_mul 4
      exact tendsto_atTop_add_const_left _ _
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun w => ?_
    rw [← dist_overPlane_north, Real.sqrt_sq dist_nonneg]
    rfl
  · refine Continuous.subtype_mk ?_ _
    unfold overPlane
    have h0 : ∀ w : ℂ, 1 + ‖w‖ ^ 2 ≠ 0 := fun w => by positivity
    fun_prop (disch := exact h0)

/-- The stereographic projection of the unit sphere from the north pole. -/
def ofSphere (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : OnePoint ℂ :=
  if p.1 2 = 1 then ∞ else (((p.1 0 + p.1 1 * I) / (1 - p.1 2) : ℂ) : OnePoint ℂ)

theorem ofSphere_toSphere (x : OnePoint ℂ) : ofSphere (toSphere x) = x := by
  induction x using OnePoint.rec with
  | infty => exact if_pos (by simp [toSphere, north])
  | coe w =>
    have h0 : (1 + ‖w‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have h0' : (1 + ‖w‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h0
    have h2 : (toSphere w).1 2 = (1 + ‖w‖ ^ 2)⁻¹ * (‖w‖ ^ 2 - 1) := by simp [toSphere, overPlane]
    have h3 : (toSphere w).1 0 = (1 + ‖w‖ ^ 2)⁻¹ * (2 * w.re) := by simp [toSphere, overPlane]
    have h4 : (toSphere w).1 1 = (1 + ‖w‖ ^ 2)⁻¹ * (2 * w.im) := by simp [toSphere, overPlane]
    rw [ofSphere, if_neg, h2, h3, h4]
    · congr 1
      push_cast
      conv_rhs => rw [← re_add_im w]
      field_simp
      ring
    · rw [h2]
      field_simp
      linarith

theorem toSphere_ofSphere (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    toSphere (ofSphere p) = p := by
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := p.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_three] using this
  apply Subtype.ext
  by_cases h : p.1 2 = 1
  · rw [ofSphere, if_pos h]
    have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have h1 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    ext i
    fin_cases i
    · simpa [toSphere, north] using h0.symm
    · simpa [toSphere, north] using h1.symm
    · simpa [toSphere, north] using h.symm
  · rw [ofSphere, if_neg h]
    have h' : 1 - p.1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have hw : ((p.1 0 + p.1 1 * I) / (1 - p.1 2) : ℂ) =
        ⟨p.1 0 / (1 - p.1 2), p.1 1 / (1 - p.1 2)⟩ := by
      have : (1 - p.1 2 : ℂ) = ((1 - p.1 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      apply Complex.ext <;> simp [-ofReal_sub, Complex.div_ofReal_re, Complex.div_ofReal_im]
    have hn : 1 + ‖(⟨p.1 0 / (1 - p.1 2), p.1 1 / (1 - p.1 2)⟩ : ℂ)‖ ^ 2 = 2 / (1 - p.1 2) := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      field_simp
      linear_combination hp
    rw [hw]
    have hn' := eq_sub_of_add_eq' hn
    ext i
    fin_cases i
    · simp [toSphere, overPlane, hn]
      field_simp
    · simp [toSphere, overPlane, hn]
      field_simp
    · simp [toSphere, overPlane, hn']
      field_simp
      ring

/-- **Stereographic projection.** The unit sphere of `ℝ³` is the Riemann sphere: the coordinate `z`
is the projection from the north pole, and `1 / z` is the conjugate of that from the south pole. -/
theorem exists_stereographic : ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ,
    ∀ p, (p.1 2 ≠ 1 → coordinate (h p) = (p.1 0 + p.1 1 * I) / (1 - p.1 2)) ∧
      (p.1 2 ≠ -1 → coordinateAtInfinity (h p) = (p.1 0 - p.1 1 * I) / (1 + p.1 2)) := by
  let e : OnePoint ℂ ≃ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨toSphere, ofSphere, ofSphere_toSphere, toSphere_ofSphere⟩
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := e) continuous_toSphere).symm, fun p => ?_⟩
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := p.2
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
    simpa [Fin.sum_univ_three] using this
  change (_ → coordinate (ofSphere p) = _) ∧ (_ → coordinateAtInfinity (ofSphere p) = _)
  refine ⟨fun h => by rw [ofSphere, if_neg h]; rfl, fun h => ?_⟩
  by_cases h1 : p.1 2 = 1
  · have h0 : p.1 0 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    have h2 : p.1 1 = 0 := by nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    rw [ofSphere, if_pos h1, h0, h2]
    simp [coordinateAtInfinity]
  · rw [ofSphere, if_neg h1]
    change 1 / _ = _
    have hc : (p.1 0 + p.1 1 * I) * (p.1 0 - p.1 1 * I) = (1 - p.1 2 : ℂ) * (1 + p.1 2) := by
      have : ((p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ) = 1 := by rw [hp]; simp
      push_cast at this
      linear_combination this - (p.1 1 : ℂ) ^ 2 * I_sq
    have ha' : 1 - p.1 2 ≠ 0 := fun h0 => h1 (by linarith)
    have hb' : 1 + p.1 2 ≠ 0 := fun h0 => h (by linarith)
    have ha : (1 - p.1 2 : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 ha'
    have hb : (1 + p.1 2 : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.2 hb'
    have hd : (p.1 0 + p.1 1 * I : ℂ) ≠ 0 := fun h0 =>
      mul_ne_zero ha hb (by rw [← hc, h0, zero_mul])
    rw [one_div_div, div_eq_div_iff hd hb, ← hc, mul_comm]

end Published2.RiemannSphere.Sanity

end
