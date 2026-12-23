/-
Tests for `Canon.Published2.VisualMeasure`: the visual measures on the sphere at infinity.
-/
import Canon.Geometry.Hyperbolic.Kleinian.GeometricFinite
import Canon.Lemmas.Links2.VisualMeasure
import Canon.Published2.HyperbolicFrame.Sanity
import Canon.Published2.KleinModel.Sanity
import Canon.Published2.VisualMeasure

/-!
# Tests for the visual measures

* The ray in the direction `v` at `x` tends to the point at infinity of `x + v` (`tendsto_ray`), and
  any orthonormal frame at `x` may be used to measure the directions (`map_coe_visualMeasure_eq`).
* The isometries carry the visual measures to each other (`map_coe_visualMeasure_mulVec`), and the
  total mass is the area of the unit sphere.
* In the boundary plane of the upper half-space the visual measure at a point of height `h` has the
  density `4 (h + r² / h)⁻²` (`visualMeasure_hyperboloidPoint`).
* On the unit sphere of `ℝⁿ` it is the measure `Hyperboloid.visualMeasure` of the library.
-/

namespace Published2.VisualMeasure.Sanity

open MeasureTheory
open scoped Pointwise
open Hyperboloid Hyperboloid.ThickThinSanity KleinModel HyperbolicFrame HyperbolicFrame.Sanity
open Matrix

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

/-- The two forms of Minkowski space in the library differ by the sign. -/
theorem form_eq_neg (v w : Fin (n + 1) → ℝ) :
    MinkowskiSpace.form (n + 1) v w = -minkowskiForm v w := by
  simp only [MinkowskiSpace.form, Matrix.toBilin'_apply, Matrix.diagonal_apply, Fin.sum_univ_succ,
    minkowskiForm]
  simp [(Fin.succ_ne_zero _).symm, add_comm]

/-- The endpoint of the ray from `x` in the direction that corresponds to `ξ`. -/
noncomputable def endpoint (x : Fin (n + 1) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : Fin (n + 1) → ℝ :=
  centralProjection (x + parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ.1))

/-- A ray of hyperbolic space ends on the sphere at infinity. -/
theorem centralProjection_add_mem (hx : x ∈ upperSheet n) {v : Fin (n + 1) → ℝ}
    (hv : minkowskiForm x v = 0) (hv1 : minkowskiForm v v = 1) :
    centralProjection (x + v) ∈ idealSphere n := by
  have h : minkowskiForm (x + v) (x + v) = 0 := by
    rw [minkowskiForm_add_left, minkowskiForm_add_right, minkowskiForm_add_right, hx.1, hv,
      minkowskiForm_comm v x, hv, hv1]
    norm_num
  refine KleinModelTests.centralProjection_mem_idealSphere (by rw [form_eq_neg, h, neg_zero])
    fun h0 => ?_
  have h2 : minkowskiForm x (x + v) = 0 := by
    suffices x + v = 0 by rw [this]; simp [minkowskiForm]
    rw [minkowskiForm, h0, mul_zero, neg_zero, zero_add, Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => mul_self_nonneg _] at h
    ext i
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact mul_self_eq_zero.1 (h i (Finset.mem_univ i))
  rw [minkowskiForm_add_right, hx.1, hv] at h2
  norm_num at h2

/-- Proportional vectors have the same projection. -/
theorem centralProjection_smul {c : ℝ} (hc : c ≠ 0) (y : Fin (n + 1) → ℝ) :
    centralProjection (c • y) = centralProjection y := by
  rw [centralProjection, centralProjection, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv,
    mul_comm c⁻¹, inv_mul_cancel_right₀ hc]

/-- The ray from `x` in the direction of the unit tangent vector `v` is the curve
`cosh s x + sinh s v`, and it tends to the point at infinity of `x + v`. -/
theorem tendsto_ray (hx : x ∈ upperSheet n) {v : Fin (n + 1) → ℝ} (hv : minkowskiForm x v = 0)
    (hv1 : minkowskiForm v v = 1) :
    Filter.Tendsto (fun s : ℝ => centralProjection (Real.cosh s • x + Real.sinh s • v)) Filter.atTop
      (nhds (centralProjection (x + v))) := by
  have h0 : (x + v) 0 ≠ 0 := fun h0 => by
    simpa [centralProjection, h0] using (centralProjection_add_mem hx hv hv1).2
  have hc : ContinuousAt centralProjection (x + v) :=
    ((continuous_apply 0).continuousAt.inv₀ h0).smul continuousAt_id
  have hs (s : ℝ) : Real.cosh s • x + Real.sinh s • v =
      (Real.exp s / 2) • (x + v + Real.exp (-(2 * s)) • (x - v)) := by
    have h : Real.exp s * Real.exp (-(2 * s)) = Real.exp (-s) := by
      rw [← Real.exp_add]
      ring_nf
    rw [Real.cosh_eq, Real.sinh_eq, ← h]
    module
  simp only [hs, centralProjection_smul (div_pos (Real.exp_pos _) two_pos).ne']
  refine hc.tendsto.comp ?_
  have h := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.tendsto_id.const_mul_atTop two_pos)).smul_const (x - v)).const_add (x + v)
  simpa using h

/-- The form of two vectors with time coordinate zero is their Euclidean inner product. -/
theorem minkowskiForm_cons_zero (ξ η : EuclideanSpace ℝ (Fin n)) :
    minkowskiForm (Fin.cons 0 ξ : Fin (n + 1) → ℝ) (Fin.cons 0 η) = inner ℝ ξ η := by
  simp [minkowskiForm, PiLp.inner_apply, mul_comm]

/-- The direction that corresponds to a unit vector is a unit tangent vector. -/
theorem direction_tangent (hx : x ∈ upperSheet n) (ξ : EuclideanSpace ℝ (Fin n)) :
    minkowskiForm x (parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ)) = 0 :=
  minkowskiForm_parallelTransport hx.1
    (by linarith [minkowskiForm_le_neg_one hx (single_zero_mem_upperSheet (n := n))]) _

/-- The directions at `x` have the inner products of the vectors of `ℝⁿ` that they correspond to. -/
theorem minkowskiForm_direction (hx : x ∈ upperSheet n) (ξ η : EuclideanSpace ℝ (Fin n)) :
    minkowskiForm (parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ))
      (parallelTransport x (Pi.single 0 1) (Fin.cons 0 η)) = inner ℝ ξ η := by
  have h (ξ : EuclideanSpace ℝ (Fin n)) :
      minkowskiForm (Pi.single 0 1 : Fin (n + 1) → ℝ) (Fin.cons 0 ξ) = 0 := by
    rw [minkowskiForm_comm, minkowskiForm_single_right]
    simp
  rw [minkowskiForm_parallelTransport_parallelTransport hx single_zero_mem_upperSheet (h ξ) (h η),
    minkowskiForm_cons_zero]

/-- All rays from `x` end at infinity. -/
theorem endpoint_mem (hx : x ∈ upperSheet n)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : endpoint x ξ ∈ idealSphere n :=
  centralProjection_add_mem hx (direction_tangent hx _) (by
    rw [minkowskiForm_direction hx, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 ξ.2,
      one_pow])

/-- The projection to the hyperplane is measurable. -/
theorem measurable_centralProjection :
    Measurable (centralProjection : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :=
  (measurable_pi_apply 0).inv.smul measurable_id

/-- The form is continuous in its second argument. -/
theorem continuous_minkowskiForm (x : Fin (n + 1) → ℝ) : Continuous (minkowskiForm x) := by
  unfold minkowskiForm
  fun_prop

/-- The end of a ray is a measurable function of its direction. -/
theorem measurable_endpoint (x : Fin (n + 1) → ℝ) : Measurable (endpoint x) := by
  have h : Continuous fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (Fin.cons 0 ξ.1 : Fin (n + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ i => simp only [Fin.cons_succ]; fun_prop
  refine measurable_centralProjection.comp (Continuous.measurable ?_)
  exact continuous_const.add (h.add ((((continuous_minkowskiForm x).comp h).div_const _).smul
    continuous_const))

/-- The sphere at infinity is a measurable set. -/
theorem measurableSet_idealSphere : MeasurableSet (idealSphere n) := by
  have h : idealSphere n = {x | minkowskiForm x x = 0} ∩ {x | x 0 = 1} := by
    ext x
    simp [idealSphere, form_eq_neg]
  rw [h]
  refine (IsClosed.inter (isClosed_eq ?_ continuous_const)
    (isClosed_eq (continuous_apply 0) continuous_const)).measurableSet
  unfold minkowskiForm
  fun_prop

/-- As a measure on Minkowski space the visual measure is the image of the measure on the unit
sphere. -/
theorem map_coe_visualMeasure (hx : x ∈ upperSheet n) :
    (visualMeasure x).map (↑) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map (endpoint x) := by
  rw [visualMeasure, map_comap_subtype_coe measurableSet_idealSphere]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  exact (ae_map_iff (p := (· ∈ idealSphere n)) (measurable_endpoint x).aemeasurable
    measurableSet_idealSphere).2 (ae_of_all _ (endpoint_mem hx))

/-- The total mass is the area of the unit sphere, `n` times the volume of the unit ball. -/
theorem visualMeasure_univ (hx : x ∈ upperSheet n) :
    visualMeasure x Set.univ = n * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [← Set.preimage_univ (f := ((↑) : idealSphere n → Fin (n + 1) → ℝ)),
    ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ, map_coe_visualMeasure hx,
    Measure.map_apply (measurable_endpoint x) MeasurableSet.univ, Set.preimage_univ,
    Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

/-- The harmonic measure is a probability measure. -/
theorem harmonicMeasure_univ {x : Fin (n + 2) → ℝ} (hx : x ∈ upperSheet (n + 1)) :
    harmonicMeasure x Set.univ = 1 := by
  rw [harmonicMeasure, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ ?_ <;> rw [visualMeasure_univ hx]
  · exact mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero) (Metric.measure_ball_pos _ _ one_pos).ne'
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne

/-- A linear isometry preserves the measure on the unit sphere. -/
theorem measurePreserving_sphere (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (⟨L ξ, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hm : Measurable (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      (⟨L ξ, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    (Continuous.subtype_mk (L.continuous.comp continuous_subtype_val) _).measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs,
    ← L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 2
  ext v
  constructor
  · rintro ⟨t, ht, _, ⟨ξ, hξ, rfl⟩, rfl⟩
    exact ⟨t, ht, _, ⟨_, hξ, rfl⟩, (L.map_smul t _).symm⟩
  · rintro ⟨t, ht, _, ⟨η, hη, rfl⟩, hv⟩
    refine ⟨t, ht, _, ⟨⟨L.symm η, by simp⟩, ?_, rfl⟩, L.injective ?_⟩
    · simpa using hη
    · simpa using hv

/-- The combination of the vectors of a frame with given coefficients has their inner products. -/
theorem minkowskiForm_sum_sum {u : Fin n → Fin (n + 1) → ℝ} (h : IsFrame x u)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    minkowskiForm (∑ i, ξ i • u i) (∑ i, η i • u i) = inner ℝ ξ η := by
  have h1 (j : Fin n) : minkowskiForm (u j) (∑ i, η i • u i) = η j := by
    rw [minkowskiForm_comm]
    simpa using (minkowskiForm_combination h 0 η).2 j
  rw [minkowskiForm_sum_left]
  simp [minkowskiForm_smul_left, h1, PiLp.inner_apply, mul_comm]

/-- The direction at `x` that corresponds to a vector of `ℝⁿ`, as a linear map. -/
noncomputable def direction (x : Fin (n + 1) → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun ξ := parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ)
  map_add' ξ η := by
    have h : (Fin.cons 0 (ξ + η).ofLp : Fin (n + 1) → ℝ) =
        Fin.cons 0 ξ.ofLp + Fin.cons 0 η.ofLp := by
      ext i
      induction i using Fin.cases <;> simp
    rw [h, parallelTransport, minkowskiForm_add_right, parallelTransport, parallelTransport]
    module
  map_smul' c ξ := by
    have h : (Fin.cons 0 (c • ξ).ofLp : Fin (n + 1) → ℝ) = c • Fin.cons 0 ξ.ofLp := by
      ext i
      induction i using Fin.cases <;> simp
    rw [h, parallelTransport, minkowskiForm_smul_right, parallelTransport]
    simp
    module

/-- The visual measure does not depend on how the unit tangent vectors at the point are compared
with the unit vectors of `ℝⁿ`: any orthonormal frame gives the same measure. -/
theorem map_coe_visualMeasure_eq {u : Fin n → Fin (n + 1) → ℝ} (h : IsFrame x u) :
    (visualMeasure x).map (↑) = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map fun ξ =>
      centralProjection (x + ∑ i, ξ.1 i • u i) := by
  have hx := h.mem_upperSheet
  let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun ξ := WithLp.toLp 2 fun i => minkowskiForm (direction x ξ) (u i)
      map_add' ξ η := by
        ext i
        simp [minkowskiForm_add_left]
      map_smul' c ξ := by
        ext i
        simp [minkowskiForm_smul_left] }
  have hf (ξ : EuclideanSpace ℝ (Fin n)) : ∑ i, f ξ i • u i = direction x ξ := by
    have := eq_sum h (direction x ξ)
    rw [minkowskiForm_comm, show minkowskiForm x (direction x ξ) = 0 from direction_tangent hx ξ,
      neg_zero, zero_smul, zero_add] at this
    exact this.symm
  let L := (f.isometryOfInner fun ξ η => by
    rw [← minkowskiForm_sum_sum h, hf, hf]
    exact minkowskiForm_direction hx ξ η).toLinearIsometryEquiv rfl
  have hF : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      centralProjection (x + ∑ i, ξ.1 i • u i) :=
    measurable_centralProjection.comp (Continuous.measurable (by fun_prop))
  have hL := measurePreserving_sphere L
  rw [map_coe_visualMeasure hx, ← hL.map_eq, Measure.map_map hF hL.measurable, hL.map_eq]
  congr 1
  ext1 ξ
  exact congrArg (fun v => centralProjection (x + v)) (hf ξ).symm

/-- The endpoint of a ray whose direction is written in a frame lies at infinity. -/
theorem centralProjection_sum_mem {u : Fin n → Fin (n + 1) → ℝ} (h : IsFrame x u)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    centralProjection (x + ∑ i, ξ.1 i • u i) ∈ idealSphere n := by
  refine centralProjection_add_mem h.mem_upperSheet ?_ ?_
  · rw [minkowskiForm_comm]
    simpa using (minkowskiForm_combination h 0 ξ.1).1
  · rw [minkowskiForm_sum_sum h, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 ξ.2,
      one_pow]

/-- A ray has the same end as its projection to the hyperplane. -/
theorem centralProjection_mulVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {y : Fin (n + 1) → ℝ}
    (hy : centralProjection y ∈ idealSphere n) :
    centralProjection (A *ᵥ centralProjection y) = centralProjection (A *ᵥ y) := by
  have h0 : y 0 ≠ 0 := fun h0 => by simpa [centralProjection, h0] using hy.2
  rw [show centralProjection y = (y 0)⁻¹ • y from rfl, mulVec_smul,
    centralProjection_smul (inv_ne_zero h0)]

/-- The isometries of hyperbolic space carry the visual measures to each other. -/
theorem map_coe_visualMeasure_mulVec (hx : x ∈ upperSheet n) {g : GL (Fin (n + 1)) ℝ}
    (hg : g ∈ lorentzGroup n) :
    (visualMeasure ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)).map (↑) =
      (visualMeasure x).map fun η =>
        centralProjection ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ η.1) := by
  have h := isFrame_parallelTransport (isFrame_single (n := n)) hx
  have hm : Measurable fun η : Fin (n + 1) → ℝ =>
      centralProjection ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ η) :=
    measurable_centralProjection.comp (Continuous.measurable (by fun_prop))
  have hm' : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      centralProjection
        (x + ∑ i, ξ.1 i • parallelTransport x (Pi.single 0 1) (Pi.single i.succ 1)) :=
    measurable_centralProjection.comp (Continuous.measurable (by fun_prop))
  rw [map_coe_visualMeasure_eq (isFrame_mulVec h hg)]
  change _ = (visualMeasure x).map ((fun η : Fin (n + 1) → ℝ => centralProjection
    ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ η)) ∘ (↑))
  rw [← Measure.map_map hm measurable_subtype_coe, map_coe_visualMeasure_eq h,
    Measure.map_map hm hm']
  congr 1
  ext1 ξ
  rw [Function.comp_apply, centralProjection_mulVec]
  · simp only [mulVec_add, mulVec_sum, mulVec_smul]
  · exact centralProjection_sum_mem h ξ

/-! ### The upper half-space -/

/-- A frame at a point of the upper half-space: the coordinate vectors of `ℂ × ℝ`, scaled by the
height, in the hyperboloid model. -/
theorem isFrame_hyperboloidPoint (p : Hyperbolic.UpperHalfSpace) :
    IsFrame (LorentzModel.hyperboloidPoint p) ![![p.z.re, 1, 0, p.z.re], ![p.z.im, 0, 1, p.z.im],
      ![(p.t ^ 2 - Complex.normSq p.z - 1) / (2 * p.t), -p.z.re / p.t, -p.z.im / p.t,
        (p.t ^ 2 - Complex.normSq p.z + 1) / (2 * p.t)]] := by
  have ht := p.t_pos
  refine ⟨⟨?_, ?_⟩, fun i => ?_, fun i j => ?_⟩
  · simp [minkowskiForm, LorentzModel.hyperboloidPoint, Fin.sum_univ_succ, Complex.normSq_apply]
    field_simp
    ring
  · simp [LorentzModel.hyperboloidPoint]
    positivity [Complex.normSq_nonneg p.z]
  · fin_cases i <;>
      simp [minkowskiForm, LorentzModel.hyperboloidPoint, Fin.sum_univ_succ,
        Complex.normSq_apply] <;>
      field_simp <;> ring
  · fin_cases i <;> fin_cases j <;>
      simp [minkowskiForm, Fin.sum_univ_succ, Complex.normSq_apply] <;>
      field_simp <;> ring

/-- The ray from the point `p = (z, t)` that leaves it in the Euclidean direction of the point of
the unit sphere over `w` ends at the point `z + t w` of the boundary plane. -/
theorem centralProjection_boundaryPoint (p : Hyperbolic.UpperHalfSpace) (w : ℂ) :
    centralProjection (LorentzModel.hyperboloidPoint p +
      ∑ i, (Stereographic.spherePoint w).1 i • (![![p.z.re, 1, 0, p.z.re], ![p.z.im, 0, 1, p.z.im],
        ![(p.t ^ 2 - Complex.normSq p.z - 1) / (2 * p.t), -p.z.re / p.t, -p.z.im / p.t,
          (p.t ^ 2 - Complex.normSq p.z + 1) / (2 * p.t)]] : Fin 3 → Fin 4 → ℝ) i) =
      boundaryPoint (p.z + p.t * w) := by
  have ht := p.t_pos
  have hw : 1 + Complex.normSq w ≠ 0 := by positivity [Complex.normSq_nonneg w]
  have hζ : 1 + Complex.normSq (p.z + p.t * w) ≠ 0 := by
    positivity [Complex.normSq_nonneg (p.z + p.t * w)]
  have h : LorentzModel.hyperboloidPoint p +
      ∑ i, (Stereographic.spherePoint w).1 i • (![![p.z.re, 1, 0, p.z.re], ![p.z.im, 0, 1, p.z.im],
        ![(p.t ^ 2 - Complex.normSq p.z - 1) / (2 * p.t), -p.z.re / p.t, -p.z.im / p.t,
          (p.t ^ 2 - Complex.normSq p.z + 1) / (2 * p.t)]] : Fin 3 → Fin 4 → ℝ) i =
      ((1 + Complex.normSq (p.z + p.t * w)) / (p.t * (1 + Complex.normSq w))) •
        (boundaryPoint (p.z + p.t * w)).1 := by
    ext i
    rw [coe_boundaryPoint]
    fin_cases i <;>
      simp [LorentzModel.hyperboloidPoint, Stereographic.spherePoint, Fin.sum_univ_succ] <;>
      field_simp <;> simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  rw [h, centralProjection_smul (by positivity), centralProjection, (boundaryPoint _).2.2, inv_one,
    one_smul]

/-- The change of variables `ζ = z + t w` of the boundary plane. -/
theorem map_withDensity_affine (p : Hyperbolic.UpperHalfSpace) :
    (volume.withDensity fun w : ℂ => ENNReal.ofReal (4 / (1 + Complex.normSq w) ^ 2)).map
      (fun w => p.z + p.t * w) = volume.withDensity fun w : ℂ =>
        ENNReal.ofReal (4 * (p.t + Complex.normSq (w - p.z) / p.t)⁻¹ ^ 2) := by
  have ht := p.t_pos
  have he : Measurable fun w : ℂ => p.z + p.t * w := by fun_prop
  have hρ : Measurable fun w : ℂ =>
      ENNReal.ofReal (4 * (p.t + Complex.normSq (w - p.z) / p.t)⁻¹ ^ 2) := by
    have h : Continuous fun w : ℂ => p.t + Complex.normSq (w - p.z) / p.t := by
      have := Complex.continuous_normSq
      fun_prop
    exact (h.measurable.inv.pow_const 2).const_mul 4 |>.ennreal_ofReal
  have hvol : (volume : Measure ℂ) =
      ENNReal.ofReal (p.t ^ 2) • volume.map fun w : ℂ => p.z + p.t * w := by
    have h := Measure.map_addHaar_smul (volume : Measure ℂ) ht.ne'
    have h' : (fun w : ℂ => p.z + p.t * w) = (p.z + ·) ∘ (p.t • ·) := by
      ext w
      simp
    rw [h', ← Measure.map_map (measurable_const_add _) (measurable_const_smul _), h,
      Measure.map_smul, map_add_left_eq_self, smul_smul, Complex.finrank_real_complex,
      abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  ext s hs
  rw [Measure.map_apply he hs, withDensity_apply _ (he hs), withDensity_apply _ hs]
  nth_rw 2 [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hs hρ he, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hw : 1 + Complex.normSq w ≠ 0 := by positivity [Complex.normSq_nonneg w]
  rw [add_sub_cancel_left, Complex.normSq_mul, Complex.normSq_ofReal]
  field_simp

/-- **The visual measure in the boundary plane**: at the point `p` of height `h` it has the density
`4 (h + r² / h)⁻²` at the distance `r` from the foot of `p`. -/
theorem visualMeasure_hyperboloidPoint (p : Hyperbolic.UpperHalfSpace) :
    visualMeasure (LorentzModel.hyperboloidPoint p) = (volume.withDensity fun w : ℂ =>
      ENNReal.ofReal (4 * (p.t + Complex.normSq (w - p.z) / p.t)⁻¹ ^ 2)).map boundaryPoint := by
  have he : Measurable fun w : ℂ => p.z + p.t * w := by fun_prop
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_idealSphere).comap_map
    (visualMeasure (LorentzModel.hyperboloidPoint p)),
    map_coe_visualMeasure_eq (isFrame_hyperboloidPoint p), Stereographic.toSphere_eq_map,
    Measure.map_map ?_ Stereographic.continuous_spherePoint.measurable, ← map_withDensity_affine,
    Measure.map_map measurable_boundaryPoint he]
  · rw [← (MeasurableEmbedding.subtype_coe measurableSet_idealSphere).comap_map (Measure.map
      (boundaryPoint ∘ _) _), Measure.map_map measurable_subtype_coe
        (measurable_boundaryPoint.comp he)]
    congr 2
    ext1 w
    exact centralProjection_boundaryPoint p w
  · exact measurable_centralProjection.comp (Continuous.measurable (by fun_prop))

/-! ### The unit sphere of `ℝⁿ` -/

/-- The two ways to project to the ball agree. -/
theorem kleinProjection_centralProjection (y : Fin (n + 1) → ℝ) :
    kleinProjection (centralProjection y) = kleinProjection y := by
  ext i
  by_cases h : y 0 = 0
  · simp [kleinProjection, centralProjection, h]
  · simp [kleinProjection, centralProjection, h, div_eq_inv_mul]

/-- The direction that corresponds to a unit vector, in coordinates. -/
theorem parallelTransport_cons (hx : x ∈ upperSheet n) (ξ : EuclideanSpace ℝ (Fin n)) :
    parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ) = rayDirection x ξ := by
  have h0 : minkowskiForm x (Fin.cons 0 ξ) = ∑ i, x i.succ * ξ i := by simp [minkowskiForm]
  have h1 : 1 + x 0 ≠ 0 := by linarith [hx.2]
  rw [parallelTransport, h0, minkowskiForm_single_right, if_pos rfl, sub_neg_eq_add]
  ext i
  induction i using Fin.cases with
  | zero => simp [rayDirection]; field_simp; ring
  | succ i => simp [rayDirection]

/-- The visual measure on the unit sphere of `ℝⁿ` in the library is the same measure. -/
theorem map_kleinProjection_visualMeasure (hx : x ∈ upperSheet n) :
    (visualMeasure x).map (fun η => kleinProjection η.1) = Hyperboloid.visualMeasure x hx := by
  have hk : Measurable (kleinProjection : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun i =>
      (measurable_pi_apply _).div (measurable_pi_apply 0))
  change (visualMeasure x).map (kleinProjection ∘ Subtype.val) = _
  rw [← Measure.map_map hk measurable_subtype_coe, map_coe_visualMeasure hx,
    Measure.map_map hk (measurable_endpoint x), Hyperboloid.visualMeasure]
  congr 1
  ext1 ξ
  rw [Function.comp_apply, endpoint, kleinProjection_centralProjection, parallelTransport_cons hx,
    rayEndpoint]

end Published2.VisualMeasure.Sanity
