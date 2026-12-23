/-
Tests for parallel fields, geodesics and the geodesic field in local coordinates.
-/
import Canon.Lemmas.Links3.Riemannian.Geodesic
import Canon.Lemmas.Links3.Riemannian.HyperbolicCurves
import Canon.Published3.Riemannian.Geodesic
import Canon.Published3.Riemannian.WarpedMetric
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Tests for geodesics in local coordinates

* In flat space parallel fields are constant and the geodesics are the straight lines, run at
  constant speed.
* In hyperbolic space a half circle orthogonal to the boundary is a geodesic, a horocycle is not,
  and parallel transport along a horocycle turns the vectors.
* Parallel fields have constant inner products, and geodesics have constant speed.
* The integral curves of the geodesic field are the geodesics with their velocities, and there is
  exactly one geodesic with a given point and velocity.
* Geodesics go over to other coordinates.
-/

namespace Published3.Riemannian.GeodesicSanity

open Set
open scoped Topology
open _root_.Riemannian (IsMetricOn PullsBackNear)

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Value.** For a constant metric the parallel fields are those with derivative zero. -/
theorem isParallelAlong_flat (B : E →L[ℝ] E →L[ℝ] ℝ) (c V : ℝ → E) (s : Set ℝ) :
    IsParallelAlong (fun _ => B) c V s ↔ ∀ t ∈ s, DifferentiableAt ℝ c t ∧ HasDerivAt V 0 t :=
  isParallelAlong_const B c V s

/-- **Value.** For a constant metric the geodesics over the whole line are the straight lines, run
at constant speed. -/
theorem isGeodesicOn_flat (B : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E) :
    IsGeodesicOn (fun _ => B) c univ ↔ ∃ a v : E, ∀ t, c t = a + t • v :=
  isGeodesicOn_const_univ B c

/-- **Non-example.** The equation at a single time is not enough: on the Euclidean line the curve
`t³` has the acceleration `0` at the time `0`, but it is not a geodesic over `{0}`. -/
theorem not_isGeodesicOn_singleton :
    ¬ IsGeodesicOn (fun _ : ℝ => innerSL ℝ) (fun t : ℝ => t ^ 3) {0} :=
  fun h => not_isOpen_singleton (0 : ℝ) h.isOpen

/-- **Value.** For a constant metric the geodesic field moves the point with the velocity and keeps
the velocity. -/
theorem geodesicField_flat (B : E →L[ℝ] E →L[ℝ] ℝ) (x v : E) :
    geodesicField (fun _ => B) (x, v) = (v, 0) := by
  simp [geodesicField, _root_.Riemannian.christoffel, _root_.Riemannian.christoffelLower]

end Flat

section Hyperbolic

/-- **Example.** In the upper half-space with the height `e^{-r}`, where the hyperbolic metric is
`dr² + e^{2r} (dμ² + dλ²)`, the half circle of radius one about the origin is a geodesic. -/
theorem isGeodesicOn_halfCircle :
    IsGeodesicOn (warpedMetric Real.exp Real.exp)
      (fun t : ℝ => !₂[Real.log (Real.cosh t), Real.tanh t, 0]) univ := by
  refine ⟨isOpen_univ, fun t _ =>
    ⟨(HyperbolicCurves.hasDerivAt_halfCircle t).differentiableAt, ?_⟩⟩
  rw [HyperbolicCurves.deriv_halfCircle]
  exact (HyperbolicCurves.hasDerivAt_deriv_halfCircle t).congr_deriv
    (HyperbolicCurves.acceleration_halfCircle t)

/-- **Non-example.** The horocycle `r = 0`, `λ = 0` is not a geodesic of hyperbolic space. -/
theorem not_isGeodesicOn_horocycle :
    ¬ IsGeodesicOn (warpedMetric Real.exp Real.exp) (fun t : ℝ => !₂[0, t, 0]) univ := by
  intro h
  have h1 := (h.isParallelAlong_deriv 0 trivial).2
  rw [HyperbolicCurves.deriv_horocycle] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
    ((HyperbolicCurves.christoffel_exp _ _ _).symm.trans
      (neg_eq_zero.1 (h1.unique (hasDerivAt_const 0 _))))
  simp at h2

/-- **Example.** Along the horocycle `r = 0`, `λ = 0` the parallel fields turn. -/
theorem isParallelAlong_horocycle :
    IsParallelAlong (warpedMetric Real.exp Real.exp) (fun t : ℝ => !₂[0, t, 0])
      (fun t => !₂[Real.sin t, Real.cos t, 0]) univ := by
  refine fun t _ => ⟨(HyperbolicCurves.hasDerivAt_horocycle t).differentiableAt,
    (HyperbolicCurves.hasDerivAt_turning t).congr_deriv ?_⟩
  rw [HyperbolicCurves.deriv_horocycle]
  refine Eq.trans ?_ (congrArg Neg.neg (HyperbolicCurves.christoffel_exp _ _ _)).symm
  ext i
  fin_cases i <;> simp

/-- **Value.** The geodesic field of hyperbolic space at the point `(0, 0, 0)` and a horizontal unit
vector: the geodesic in this direction descends. -/
theorem geodesicField_hyperbolic :
    geodesicField (warpedMetric Real.exp Real.exp) (0, !₂[0, 1, 0]) =
      (!₂[0, 1, 0], !₂[1, 0, 0]) := by
  refine Prod.ext rfl ((congrArg Neg.neg (HyperbolicCurves.christoffel_exp _ _ _)).trans ?_)
  ext i
  fin_cases i <;> simp

end Hyperbolic

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Property.** The integral curves of the geodesic field over an open set of times are the
geodesics with their velocities. -/
theorem isGeodesicOn_iff_isIntegralCurveOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E) {s : Set ℝ}
    (hs : IsOpen s) :
    IsGeodesicOn g c s ↔
      ∃ v : ℝ → E, IsIntegralCurveOn (fun t => (c t, v t)) (fun _ => geodesicField g) s := by
  constructor
  · intro h
    refine ⟨deriv c, fun t ht => ?_⟩
    have := h.isParallelAlong_deriv t ht
    exact (this.1.hasDerivAt.prodMk this.2).hasDerivWithinAt
  · rintro ⟨v, h⟩
    have h1 : ∀ t ∈ s, HasDerivAt (fun t => (c t, v t)) (geodesicField g (c t, v t)) t :=
      fun t ht => (h t ht).hasDerivAt (hs.mem_nhds ht)
    have hc : ∀ t ∈ s, HasDerivAt c (v t) t := fun t ht =>
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (h1 t ht)
    have hv : ∀ t ∈ s, HasDerivAt v (-_root_.Riemannian.christoffel g (c t) (v t) (v t)) t :=
      fun t ht => (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (h1 t ht)
    refine ⟨hs, fun t ht => ⟨(hc t ht).differentiableAt, ?_⟩⟩
    rw [(hc t ht).deriv]
    exact (hv t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr => (hc r hr).deriv)

end General

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}

/-- **Property.** Parallel fields along a curve have constant inner products. -/
theorem isParallelAlong_inner (hg : IsMetricOn g U) {c V W : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hc : MapsTo c s U) (hV : IsParallelAlong g c V s)
    (hW : IsParallelAlong g c W s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (c a) (V a) (W a) = g (c b) (V b) (W b) := by
  have hd : ∀ t ∈ s, HasDerivAt (fun t => g (c t) (V t) (W t)) 0 t := fun t ht =>
    (_root_.Riemannian.hasDerivAt_apply_field hg (hc ht) (hV t ht).1.hasDerivAt (hV t ht).2
      (hW t ht).2).congr_deriv (by simp)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv)
    ha hb

/-- **Property.** Geodesics have constant speed. -/
theorem isGeodesicOn_speed (hg : IsMetricOn g U) {c : ℝ → E} {s : Set ℝ} (hs' : IsPreconnected s)
    (hc : MapsTo c s U) (h : IsGeodesicOn g c s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (c a) (deriv c a) (deriv c a) = g (c b) (deriv c b) (deriv c b) :=
  isParallelAlong_inner hg h.isOpen hs' hc h.isParallelAlong_deriv h.isParallelAlong_deriv ha hb

/-- **Property.** Through every point of the domain of a metric there is a geodesic with any given
velocity. -/
theorem exists_isGeodesicOn (hg : IsMetricOn g U) {p : E} (hp : p ∈ U) (v : E) :
    ∃ c : ℝ → E, ∃ δ > 0, c 0 = p ∧ deriv c 0 = v ∧ MapsTo c (Ioo (-δ) δ) U ∧
      IsGeodesicOn g c (Ioo (-δ) δ) := by
  have hG : ContDiffAt ℝ 1 (geodesicField g) (p, v) := by
    rw [← geodesicField_eq]
    exact ((_root_.Riemannian.contDiffOn_geodesicField hg).contDiffAt
      ((hg.isOpen.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).of_le (by simp)
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hG.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 ((hα 0 h0).continuousAt.preimage_mem_nhds
    ((hg.isOpen.prod isOpen_univ).mem_nhds (by rw [hα0]; exact ⟨hp, trivial⟩)))
  have hsub : Ioo (-min δ ε) (min δ ε) ⊆ Ioo (-ε) ε :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  refine ⟨fun t => (α t).1, min δ ε, lt_min hδ hε, by simp [hα0], ?_, fun t ht => ?_, ?_⟩
  · have := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0 (hα 0 h0)
    rw [hα0] at this
    exact this.deriv
  · refine (hδU ?_).1
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_left δ ε], by linarith [ht.2, min_le_left δ ε]⟩
  · refine (isGeodesicOn_iff_isIntegralCurveOn g _ isOpen_Ioo).2 ⟨fun t => (α t).2, fun t ht => ?_⟩
    exact (hα t (hsub ht)).hasDerivWithinAt

/-- **Property.** Two geodesics with the same point and the same velocity at some time are equal. -/
theorem isGeodesicOn_unique (hg : IsMetricOn g U) {c c' : ℝ → E} {s : Set ℝ}
    (hs : IsPreconnected s) (hc : MapsTo c s U) (hc' : MapsTo c' s U) (h : IsGeodesicOn g c s)
    (h' : IsGeodesicOn g c' s) {a : ℝ} (ha : a ∈ s) (h0 : c a = c' a)
    (h1 : deriv c a = deriv c' a) : EqOn c c' s :=
  (isGeodesicOn_iff.2 ⟨hc, h⟩).eqOn_of_eq (isGeodesicOn_iff.2 ⟨hc', h'⟩) hg hs ha h0 h1

/-- **Property.** A change of coordinates `τ` carries geodesics to geodesics. -/
theorem isGeodesicOn_comp {g' : E → E →L[ℝ] E →L[ℝ] ℝ} {U' : Set E} (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') {τ : E → E} (hτ : ContDiffOn ℝ 2 τ U) (hτU : MapsTo τ U U')
    (hp : ∀ y ∈ U, ∀ u v, g y u v = g' (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v)) {c : ℝ → E}
    {s : Set ℝ} (hc : MapsTo c s U) (h : IsGeodesicOn g c s) : IsGeodesicOn g' (τ ∘ c) s :=
  (isGeodesicOn_iff.1 ((isGeodesicOn_iff.2 ⟨hc, h⟩).comp hg hg'
    (fun _ ht => hτ.contDiffAt (hg.isOpen.mem_nhds (hc ht))) (fun _ ht => hτU (hc ht))
    fun _ ht => Filter.eventually_of_mem (hg.isOpen.mem_nhds (hc ht)) hp).1).2

end Metric

end Published3.Riemannian.GeodesicSanity
