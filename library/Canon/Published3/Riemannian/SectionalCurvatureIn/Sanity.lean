/-
Tests for bounds of the sectional curvatures.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.WarpedExpCurvature
import Canon.Published3.Riemannian.SectionalCurvatureIn
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.CurvatureNorm.Sanity

/-!
# Tests for bounds of the sectional curvatures

* Every chart of the atlas gives the same condition.
* Constant curvature `κ` is the case `K = {κ}`; Euclidean space, the round sphere and hyperbolic
  space.
* The sectional curvatures of the product of the hyperbolic plane and a line fill the interval
  `[-1, 0]` at every point.
-/

namespace Published3.Riemannian.SectionalCurvatureInSanity

open scoped Manifold ContDiff
open Bundle Set
open _root_.Riemannian (sectionalCurvature HasConstantCurvature IsMetricOn warpedMetric
  hyperbolicPlaneLineMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {s : Set M} {K : Set ℝ}

set_option maxSynthPendingDepth 3 in
/-- The condition holds in every chart of the atlas. -/
theorem chart_mem (h : SectionalCurvatureIn g s K)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {x : M} (hs : x ∈ s) (hx : x ∈ e.source)
    {u v : EuclideanSpace ℝ (Fin n)} (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric g.inner e) (e x) u v ∈ K := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hcx : c x ∈ c.target := c.map_source (mem_chart_source _ x)
  have hl : c.symm (c x) = x := c.left_inv (mem_chart_source _ x)
  have hp := _root_.Riemannian.pullsBackNear_chartMetric g hc he hcx (by rwa [hl])
  have hm := _root_.Riemannian.isMetricOn_chartMetric g hc
  have h0 : (e ∘ c.symm) (c x) = e x := congrArg e hl
  obtain ⟨u', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp u
  obtain ⟨v', rfl⟩ := _root_.Riemannian.surjective_fderiv_of_pullsBack hm hcx hp v
  rw [← h0, _root_.Riemannian.sectionalCurvature_pullback hm
    (_root_.Riemannian.isMetricOn_chartMetric g he) hcx (h0 ▸ e.map_source hx)
    ((_root_.Riemannian.contDiffAt_transition hc he hcx (by rwa [hl])).of_le
      (WithTop.coe_le_coe.2 le_top)) hp]
  refine h x hs u' v' (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b ?_)
  rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]

/-- Constant curvature `κ` is the case of all points and the set `{κ}`. -/
theorem univ_singleton_iff {κ : ℝ} :
    SectionalCurvatureIn g univ {κ} ↔ HasConstantCurvature g κ := by
  refine ⟨fun h e he y hy u v huv => ?_, fun h x _ u v huv =>
    h _ (chart_mem_atlas _ x) _ ((chartAt _ x).map_source (mem_chart_source _ x)) u v huv⟩
  have := chart_mem h he (mem_univ (e.symm y)) (e.map_target hy) huv
  rwa [e.right_inv hy] at this

/-- Only the points of the set `s` matter. -/
theorem union_iff {t : Set M} :
    SectionalCurvatureIn g (s ∪ t) K ↔ SectionalCurvatureIn g s K ∧ SectionalCurvatureIn g t K :=
  ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- At no point there is nothing to ask. -/
theorem of_empty : SectionalCurvatureIn g ∅ K := fun _ h => h.elim

/-- The round sphere of dimension `n` has the sectional curvature `1`. -/
theorem sphere (n : ℕ) : SectionalCurvatureIn (_root_.Riemannian.sphereRoundMetric n) univ {1} :=
  univ_singleton_iff.2 (_root_.Riemannian.hasConstantCurvature_sphereRoundMetric n)

/-- In the identity chart of `ℝ³` the coordinate expression of a metric is the metric. -/
theorem chartMetric_hyperbolicPlaneLineMetric (x : EuclideanSpace ℝ (Fin 3)) :
    chartMetric (M := EuclideanSpace ℝ (Fin 3)) hyperbolicPlaneLineMetric.inner
      (chartAt (EuclideanSpace ℝ (Fin 3)) x) = warpedMetric Real.exp fun _ => 1 :=
  funext fun z => _root_.Riemannian.Pinched.chartMetric_refl (warpedMetric Real.exp fun _ => 1) z

/-- For the product of the hyperbolic plane and a line the sectional curvature of the plane of `u`
and `v` is `-A / (A + B)`, where `A` and `A + B` are the squares of the area of the parallelogram of
`u` and `v` after and before the projection to the hyperbolic plane. -/
theorem sectionalCurvature_product (x u v : EuclideanSpace ℝ (Fin 3)) :
    sectionalCurvature (warpedMetric Real.exp fun _ => 1) x u v =
      -(Real.exp (x 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2) /
        (Real.exp (x 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
          Real.exp (x 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  rw [sectionalCurvature, _root_.Riemannian.warpedMetric_gram,
    _root_.Riemannian.warpedMetric_exp_curvature_apply contDiffAt_const one_ne_zero]
  simp only [deriv_const', one_pow, one_mul, mul_one, mul_zero, zero_mul, add_zero]
  congr 1
  ring

/-- The sectional curvatures of the product of the hyperbolic plane and a line fill the interval
`[-1, 0]` at every point. -/
theorem product_iff (x : EuclideanSpace ℝ (Fin 3)) :
    SectionalCurvatureIn hyperbolicPlaneLineMetric {x} K ↔ Icc (-1) 0 ⊆ K := by
  have key : SectionalCurvatureIn hyperbolicPlaneLineMetric {x} K ↔
      ∀ u v, LinearIndependent ℝ ![u, v] →
        sectionalCurvature (warpedMetric Real.exp fun _ => 1) x u v ∈ K := by
    rw [← chartMetric_hyperbolicPlaneLineMetric x]
    exact ⟨fun h => h x rfl, fun h y hy => by cases hy; exact h⟩
  have he := Real.exp_pos (x 0)
  rw [key]
  constructor
  · intro h k hk
    have h1 : √(-k) ^ 2 = -k := Real.sq_sqrt (neg_nonneg.2 hk.2)
    have h2 : √(1 + k) ^ 2 = 1 + k := Real.sq_sqrt (by linarith [hk.1])
    let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[0, √(-k) / Real.exp (x 0), √(1 + k)]
    have huv : LinearIndependent ℝ ![u, v] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h3 : a = 0 := by simpa [u, v] using congrFun (congrArg WithLp.ofLp hab) 0
      have h4 : b = 0 ∨ √(-k) = 0 := by
        simpa [u, v, he.ne'] using congrFun (congrArg WithLp.ofLp hab) 1
      have h5 : b = 0 ∨ √(1 + k) = 0 := by
        simpa [u, v] using congrFun (congrArg WithLp.ofLp hab) 2
      refine ⟨h3, h4.elim id fun h4 => h5.elim id fun h5 => ?_⟩
      rw [h4] at h1
      rw [h5] at h2
      linarith
    have h3 := h u v huv
    rw [sectionalCurvature_product] at h3
    convert h3 using 1
    simp [u, v]
    field_simp
    rw [h1, h2]
    ring
  · intro h u v huv
    rw [sectionalCurvature_product]
    have hg := _root_.Riemannian.warpedMetric_gram_pos (f := Real.exp) (h := fun _ => 1) (y := x)
      he.ne' one_ne_zero huv
    simp only [one_pow, one_mul, mul_one] at hg
    refine h ⟨?_, ?_⟩
    · rw [le_div_iff₀ hg]
      nlinarith [sq_nonneg (u 0 * v 2 - u 2 * v 0),
        mul_nonneg (sq_nonneg (Real.exp (x 0))) (sq_nonneg (u 1 * v 2 - u 2 * v 1))]
    · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) hg.le

end Published3.Riemannian.SectionalCurvatureInSanity
