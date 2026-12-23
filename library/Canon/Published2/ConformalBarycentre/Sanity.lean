import Canon.Published2.ConformalBarycentre
import Canon.Published2.VisualMeasure.Sanity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests of the conformal barycentres

* The vector `ξ / ⟨x, ξ⟩ - x` is a unit tangent vector at `x`, and its ray tends to `ξ`.
* A point is a barycentre of the visual measure at this point; the centre of the ball is a
  barycentre of the measures with centre of mass zero; point masses have no barycentre.
* The isometries of hyperbolic space carry barycentres to barycentres.
* A barycentre is a minimum of the averaged Busemann function.
-/

noncomputable section

open MeasureTheory

namespace Published2.ConformalBarycentreTests

open KleinModel Hyperboloid VisualMeasure VisualMeasure.Sanity ThickThinSanity
open MinkowskiSpace

variable {n : ℕ} {x : Fin (n + 1) → ℝ}

/-! ### The unit tangent vectors -/

/-- A point of the hyperboloid has positive products with the points at infinity. -/
theorem form_pos (hx : form (n + 1) x x = 1) (h0 : 0 < x 0) (ξ : idealSphere n) :
    0 < form (n + 1) x ξ := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => x i.succ)
    fun i => ξ.1 i.succ
  have h1 := ξ.2.1
  rw [form_eq_neg, minkowskiForm] at hx h1 ⊢
  simp only [ξ.2.2, mul_one, ← sq] at h1 hx ⊢
  have h2 : ∑ i : Fin n, ξ.1 i.succ ^ 2 = 1 := by linarith
  have h3 : ∑ i : Fin n, x i.succ ^ 2 = x 0 ^ 2 - 1 := by linarith
  rw [h2, h3] at h
  have h4 := abs_lt_of_sq_lt_sq (a := ∑ i : Fin n, x i.succ * ξ.1 i.succ) (by linarith) h0.le
  linarith [(abs_lt.1 h4).2]

/-- The vector in the definition is a unit tangent vector at `x`. -/
theorem form_direction (hx : form (n + 1) x x = 1) (h0 : 0 < x 0) (ξ : idealSphere n) :
    form (n + 1) x ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) = 0 ∧
      form (n + 1) ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) = -1 := by
  have h := (form_pos hx h0 ξ).ne'
  have h' : form (n + 1) ξ x = form (n + 1) x ξ := by
    rw [form_eq_neg, form_eq_neg, minkowskiForm_comm]
  simp [hx, ξ.2.1, h, h']

/-- The ray in the direction of this vector tends to the point at infinity. -/
theorem tendsto_direction (hx : form (n + 1) x x = 1) (h0 : 0 < x 0) (ξ : idealSphere n) :
    Filter.Tendsto (fun s : ℝ => centralProjection
      (Real.cosh s • x + Real.sinh s • ((form (n + 1) x ξ)⁻¹ • ξ.1 - x))) Filter.atTop
      (nhds ξ) := by
  obtain ⟨h1, h2⟩ := form_direction hx h0 ξ
  rw [form_eq_neg x x] at hx
  rw [form_eq_neg x (_ - _)] at h1
  rw [form_eq_neg (_ - _)] at h2
  convert tendsto_ray ⟨neg_eq_iff_eq_neg.1 hx, h0⟩ (neg_eq_zero.1 h1) (neg_inj.1 h2)
  rw [add_sub_cancel, centralProjection_smul (inv_ne_zero (form_pos (by
    rw [form_eq_neg, hx]) h0 ξ).ne'), centralProjection, ξ.2.2, inv_one, one_smul]

/-! ### The equation of the barycentre -/

/-- The sphere at infinity is compact. -/
theorem isCompact_idealSphere (n : ℕ) : IsCompact (idealSphere n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall
    (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset fun ξ hξ => ?_)
  · have h : idealSphere n = {x | minkowskiForm x x = 0} ∩ {x | x 0 = 1} := by
      ext x
      simp [idealSphere, form_eq_neg]
    rw [h]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (isClosed_eq (continuous_apply 0) continuous_const)
    unfold minkowskiForm
    fun_prop
  · rw [KleinModelTests.idealSphere_eq_image] at hξ
    obtain ⟨v, hv, rfl⟩ := hξ
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine Fin.cases (by simp) fun i => ?_
    rw [Fin.cons_succ, Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hv]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ i)

/-- A continuous function on the sphere at infinity is integrable for every finite measure. -/
theorem integrable {E : Type*} [NormedAddCommGroup E] (μ : FiniteMeasure (idealSphere n))
    {f : idealSphere n → E} (hf : Continuous f) : Integrable f (μ : Measure (idealSphere n)) := by
  have := isCompact_iff_compactSpace.1 (isCompact_idealSphere n)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The weighted null vectors depend continuously on the point at infinity. -/
theorem continuous_weighted (hx : form (n + 1) x x = 1) (h0 : 0 < x 0) :
    Continuous fun ξ : idealSphere n => (form (n + 1) x ξ)⁻¹ • ξ.1 := by
  refine Continuous.smul (Continuous.inv₀ ?_ fun ξ => (form_pos hx h0 ξ).ne')
    continuous_subtype_val
  simp only [form_eq_neg]
  exact ((continuous_minkowskiForm x).comp continuous_subtype_val).neg

/-- The point `x` is a barycentre if the null vectors of the points at infinity, divided by their
products with `x`, have the mean value `x`. -/
theorem isConformalBarycentre_iff {μ : FiniteMeasure (idealSphere n)}
    (hx : form (n + 1) x x = 1) (h0 : 0 < x 0) :
    IsConformalBarycentre μ x ↔
      ∫ ξ : idealSphere n, (form (n + 1) x ξ)⁻¹ • ξ.1 ∂μ = (μ.mass : ℝ) • x := by
  rw [IsConformalBarycentre, integral_sub (integrable μ (continuous_weighted hx h0))
    (integrable μ continuous_const), integral_const, sub_eq_zero]
  simp only [hx, h0, true_and]
  rfl

/-- The centre of the ball is a barycentre if it is the centre of mass. -/
theorem isConformalBarycentre_single_iff (μ : FiniteMeasure (idealSphere n)) :
    IsConformalBarycentre μ (Pi.single 0 1) ↔
      ∀ i : Fin n, ∫ ξ : idealSphere n, ξ.1 i.succ ∂μ = 0 := by
  have h (ξ : idealSphere n) : form (n + 1) (Pi.single 0 1) ξ = 1 := by
    rw [form_eq_neg, minkowskiForm_comm, minkowskiForm_single_right, if_pos rfl, ξ.2.2, neg_neg]
  have h1 : form (n + 1) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
    rw [form_eq_neg, minkowskiForm_single_right, if_pos rfl]
    simp
  rw [isConformalBarycentre_iff h1 (by simp), funext_iff]
  simp only [h, inv_one, one_smul]
  have h2 (i : Fin (n + 1)) : (∫ ξ : idealSphere n, ξ.1 ∂μ) i = ∫ ξ : idealSphere n, ξ.1 i ∂μ :=
    eval_integral (fun i => integrable μ ((continuous_apply i).comp continuous_subtype_val)) i
  simp only [h2]
  constructor
  · intro h3 i
    simpa using h3 i.succ
  · intro h3
    refine Fin.cases ?_ fun i => by simpa using h3 i
    simp only [fun ξ : idealSphere n => ξ.2.2, integral_const]
    simp
    rfl

/-- The barycentres do not depend on the total mass. -/
theorem isConformalBarycentre_smul_iff (μ : FiniteMeasure (idealSphere n)) {c : NNReal}
    (hc : c ≠ 0) : IsConformalBarycentre (c • μ) x ↔ IsConformalBarycentre μ x := by
  rw [IsConformalBarycentre, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    smul_eq_zero_iff_right hc, IsConformalBarycentre]

/-- For the measure zero all points of the hyperboloid, and no other vectors, are barycentres. -/
theorem isConformalBarycentre_zero_iff :
    IsConformalBarycentre (0 : FiniteMeasure (idealSphere n)) x ↔ x ∈ upperSheet n := by
  simp [IsConformalBarycentre, upperSheet, form_eq_neg, neg_eq_iff_eq_neg]

/-- A point mass has no barycentre. -/
theorem not_isConformalBarycentre_dirac (ξ : idealSphere n) :
    ¬ IsConformalBarycentre ⟨Measure.dirac ξ, inferInstance⟩ x := by
  rintro ⟨hx, h0, h⟩
  have h1 := (form_direction hx h0 ξ).2
  simp only [FiniteMeasure.toMeasure_mk, integral_dirac] at h
  simp [h] at h1

/-- On the line a point is a barycentre of the two points at infinity with equal masses. -/
theorem isConformalBarycentre_value (ξ η : idealSphere 1) (hξ : ξ.1 = ![1, 1])
    (hη : η.1 = ![1, -1]) :
    IsConformalBarycentre ⟨Measure.dirac ξ + Measure.dirac η, inferInstance⟩ ![5 / 4, 3 / 4] := by
  have h (a b c d : ℝ) : form (1 + 1) ![a, b] ![c, d] = a * c - b * d := by
    rw [form_eq_neg, minkowskiForm_two]
    ring
  refine ⟨by rw [h]; norm_num, by norm_num, ?_⟩
  rw [FiniteMeasure.toMeasure_mk, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac, hξ, hη, h, h]
  ext i
  fin_cases i <;> norm_num

/-! ### Visual measures -/

/-- The visual measures are finite. -/
theorem isFiniteMeasure_visualMeasure (hx : x ∈ upperSheet n) :
    IsFiniteMeasure (visualMeasure x) := by
  refine ⟨?_⟩
  rw [visualMeasure_univ hx]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) measure_ball_lt_top

/-- A point is a barycentre of the visual measure at this point. -/
theorem isConformalBarycentre_visualMeasure (hx : x ∈ upperSheet n)
    [IsFiniteMeasure (visualMeasure x)] :
    IsConformalBarycentre ⟨visualMeasure x, inferInstance⟩ x := by
  have hx1 : form (n + 1) x x = 1 := by rw [form_eq_neg, hx.1, neg_neg]
  refine ⟨hx1, hx.2, ?_⟩
  have hm : Measurable fun y : Fin (n + 1) → ℝ => (form (n + 1) x y)⁻¹ • y - x := by
    simp only [form_eq_neg]
    exact ((continuous_minkowskiForm x).measurable.neg.inv.smul measurable_id).sub_const x
  rw [FiniteMeasure.toMeasure_mk, ← integral_map (φ := fun ξ : idealSphere n => ξ.1)
    measurable_subtype_coe.aemeasurable (f := fun y => (form (n + 1) x y)⁻¹ • y - x)
    hm.aestronglyMeasurable, map_coe_visualMeasure hx,
    integral_map (measurable_endpoint x).aemeasurable hm.aestronglyMeasurable]
  have he (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (form (n + 1) x (endpoint x ξ))⁻¹ • endpoint x ξ - x =
        parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ.1) := by
    have h0 := (endpoint_mem hx ξ).2
    rw [endpoint, centralProjection] at h0 ⊢
    have h1 : form (n + 1) x (x + parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ.1)) = 1 := by
      rw [form_eq_neg, minkowskiForm_add_right, hx.1, direction_tangent hx, add_zero, neg_neg]
    rw [map_smul, h1, smul_eq_mul, mul_one, inv_smul_smul₀ (left_ne_zero_of_mul_eq_one h0),
      add_sub_cancel_left]
  have hc : Continuous fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      parallelTransport x (Pi.single 0 1) (Fin.cons 0 ξ.1) := by
    have h : Continuous fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (Fin.cons 0 ξ.1 : Fin (n + 1) → ℝ) :=
      continuous_pi (Fin.cases continuous_const fun i => by simp only [Fin.cons_succ]; fun_prop)
    exact h.add ((((continuous_minkowskiForm x).comp h).div_const _).smul continuous_const)
  have hn := measurePreserving_sphere (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
  simp only [he]
  refine self_eq_neg.1 ?_
  nth_rw 1 [← hn.map_eq]
  rw [integral_map hn.measurable.aemeasurable hc.aestronglyMeasurable, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h1 : (Fin.cons 0 (LinearIsometryEquiv.neg ℝ ξ.1 : EuclideanSpace ℝ (Fin n)).ofLp :
      Fin (n + 1) → ℝ) = (-1 : ℝ) • Fin.cons 0 ξ.1 := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [h1, parallelTransport, minkowskiForm_smul_right]
  module

/-! ### Isometries -/

/-- The isometries of hyperbolic space carry the barycentres of a measure to those of its image. -/
theorem isConformalBarycentre_map_iff (A : orthogonalGroup (n + 1))
    (μ : FiniteMeasure (idealSphere n)) {φ : idealSphere n → idealSphere n}
    (hφ : ∀ ξ, (φ ξ).1 = centralProjection (A.1 ξ.1)) (h0 : 0 < x 0) (h1 : 0 < A.1 x 0) :
    IsConformalBarycentre (μ.map φ) (A.1 x) ↔ IsConformalBarycentre μ x := by
  have hA := A.2
  have hc : Continuous A.1 := A.1.toLinearMap.continuous_of_finiteDimensional
  have hm : Measurable φ := by
    refine Measurable.subtype_mk (f := fun ξ => (φ ξ).1) ?_
    simp only [hφ]
    exact measurable_centralProjection.comp (hc.measurable.comp measurable_subtype_coe)
  rw [IsConformalBarycentre, IsConformalBarycentre, hA]
  simp only [h0, h1, true_and]
  refine and_congr_right fun hx => ?_
  have hx' : form (n + 1) (A.1 x) (A.1 x) = 1 := by rw [hA, hx]
  have hf : Continuous fun ξ : idealSphere n =>
      (form (n + 1) (A.1 x) ξ)⁻¹ • ξ.1 - A.1 x := (continuous_weighted hx' h1).sub continuous_const
  have he (ξ : idealSphere n) : (form (n + 1) (A.1 x) (φ ξ))⁻¹ • (φ ξ).1 - A.1 x =
      A.1.toContinuousLinearEquiv ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) := by
    have h2 := (φ ξ).2.2
    rw [hφ, centralProjection] at h2 ⊢
    rw [map_smul, hA, smul_eq_mul, mul_inv, mul_comm, mul_smul,
      inv_smul_smul₀ (left_ne_zero_of_mul_eq_one h2)]
    simp
  rw [FiniteMeasure.toMeasure_map, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  simp only [he, ContinuousLinearEquiv.integral_comp_comm]
  exact map_eq_zero_iff _ A.1.injective

/-! ### The averaged Busemann function -/

/-- The quotient of the products of two points of the hyperboloid with a point at infinity lies
between `exp (-s)` and `exp s`, for the distance `s` of the two points. -/
theorem sub_sq_le {y : Fin (n + 1) → ℝ} (hx : form (n + 1) x x = 1) (h0 : 0 < x 0)
    (hy : form (n + 1) y y = 1) (ξ : idealSphere n) :
    (form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x)) ^ 2 ≤ form (n + 1) x y ^ 2 - 1 := by
  obtain ⟨h1, h2⟩ := form_direction hx h0 ξ
  set u := (form (n + 1) x ξ)⁻¹ • ξ.1 - x
  have hs (v w : Fin (n + 1) → ℝ) : form (n + 1) v w = form (n + 1) w v := by
    rw [form_eq_neg, form_eq_neg, minkowskiForm_comm]
  have h3 : form (n + 1) x (y - form (n + 1) x y • x + form (n + 1) y u • u) = 0 := by
    simp [hx, h1]
  have h4 := minkowskiForm_self_nonneg_of_orthogonal
    ⟨by rw [← neg_eq_iff_eq_neg, ← form_eq_neg, hx], h0⟩
    (neg_eq_zero.1 ((form_eq_neg _ _).symm.trans h3))
  rw [← neg_nonpos, ← form_eq_neg] at h4
  simp [hx, h1, h2, hy, hs u, hs y x] at h4
  linarith

/-- The Busemann function is convex: its growth from `x` to `y` is at least the distance `s` of
the two points times its derivative at `x` in the direction of `y`. -/
theorem exists_mul_le_log {y : Fin (n + 1) → ℝ} (hx : form (n + 1) x x = 1) (h0 : 0 < x 0)
    (hy : form (n + 1) y y = 1) (hy0 : 0 < y 0) : ∃ s : ℝ, ∀ ξ : idealSphere n,
      s * form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) ≤
        Real.log (form (n + 1) y ξ / form (n + 1) x ξ) := by
  have hc := minkowskiForm_le_neg_one (x := x) (y := y)
    ⟨by rw [← neg_eq_iff_eq_neg, ← form_eq_neg, hx], h0⟩
    ⟨by rw [← neg_eq_iff_eq_neg, ← form_eq_neg, hy], hy0⟩
  rw [← neg_le_neg_iff, neg_neg, ← form_eq_neg] at hc
  have hq (ξ : idealSphere n) : form (n + 1) y ξ / form (n + 1) x ξ =
      form (n + 1) x y + form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) := by
    have hs : form (n + 1) y x = form (n + 1) x y := by
      rw [form_eq_neg, form_eq_neg, minkowskiForm_comm]
    simp [hs, div_eq_inv_mul]
  have hb := sub_sq_le hx h0 hy
  set c := form (n + 1) x y
  rcases hc.eq_or_lt with h1 | h1
  · refine ⟨0, fun ξ => ?_⟩
    have h2 : form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x) = 0 := by
      have := hb ξ
      rw [← h1] at this
      nlinarith [sq_nonneg (form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x))]
    rw [hq, h2, ← h1]
    simp
  · have hr : 0 < √(c ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have hr2 : √(c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    refine ⟨Real.log (c + √(c ^ 2 - 1)) / √(c ^ 2 - 1), fun ξ => ?_⟩
    have hb' := abs_le.1 (abs_le_of_sq_le_sq ((hb ξ).trans_eq hr2.symm) hr.le)
    rw [hq]
    set r := √(c ^ 2 - 1)
    set a := form (n + 1) y ((form (n + 1) x ξ)⁻¹ • ξ.1 - x)
    have hp : 0 < c + r := by linarith
    have he : Real.exp (-Real.log (c + r)) = c - r := by
      rw [Real.exp_neg, Real.exp_log hp]
      exact inv_eq_of_mul_eq_one_right (by linarith)
    have hm : 0 < c - r := he ▸ Real.exp_pos _
    have ha1 : 0 ≤ (1 + a / r) / 2 := by
      have := (le_div_iff₀ hr).2 ((neg_one_mul r).trans_le hb'.1)
      linarith
    have ha2 : 0 ≤ (1 - a / r) / 2 := by
      have := (div_le_one hr).2 hb'.2
      linarith
    have h2 := convexOn_exp.2 (Set.mem_univ (Real.log (c + r))) (Set.mem_univ (-Real.log (c + r)))
      ha1 ha2 (by ring)
    rw [Real.exp_log hp, he, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h2
    rw [Real.le_log_iff_exp_le (by linarith)]
    calc
      _ = _ := congrArg Real.exp (by ring)
      _ ≤ _ := h2
      _ = c + a := by
        field_simp
        ring

/-- A barycentre is a minimum of the averaged Busemann function: `log (⟨y, ξ⟩ / ⟨x, ξ⟩)` is the
difference of the values at `y` and at `x` of the Busemann function of the point at infinity `ξ`. -/
theorem integral_log_nonneg {μ : FiniteMeasure (idealSphere n)} (h : IsConformalBarycentre μ x)
    {y : Fin (n + 1) → ℝ} (hy : form (n + 1) y y = 1) (hy0 : 0 < y 0) :
    0 ≤ ∫ ξ : idealSphere n, Real.log (form (n + 1) y ξ / form (n + 1) x ξ) ∂μ := by
  obtain ⟨hx, h0, h⟩ := h
  obtain ⟨s, hs⟩ := exists_mul_le_log hx h0 hy hy0
  have hc : Continuous fun ξ : idealSphere n => (form (n + 1) x ξ)⁻¹ • ξ.1 - x :=
    (continuous_weighted hx h0).sub continuous_const
  have h1 := ((form (n + 1) y).toContinuousLinearMap).integral_comp_comm (integrable μ hc)
  rw [h, map_zero] at h1
  have hp (z : Fin (n + 1) → ℝ) : Continuous fun ξ : idealSphere n => form (n + 1) z ξ :=
    (form (n + 1) z).continuous_of_finiteDimensional.comp continuous_subtype_val
  refine le_of_eq_of_le ?_ (integral_mono
    (integrable μ (((form (n + 1) y).continuous_of_finiteDimensional.comp hc).const_mul s))
    (integrable μ (((hp y).div (hp x) fun ξ => (form_pos hx h0 ξ).ne').log fun ξ =>
      (div_pos (form_pos hy hy0 ξ) (form_pos hx h0 ξ)).ne')) hs)
  rw [integral_const_mul]
  exact (mul_eq_zero_of_right s h1).symm

end Published2.ConformalBarycentreTests

end
