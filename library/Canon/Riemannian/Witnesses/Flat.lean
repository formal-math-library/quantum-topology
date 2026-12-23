/-
Flat manifolds as witnesses of complete metrics with prescribed curvatures: quotients of a
Euclidean space by a group of translations, the flat torus.
-/
import Canon.Riemannian.Witnesses
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Flat manifolds

The witnesses of `Canon.Riemannian.Witnesses` live on `ℝⁿ` or on spaces homeomorphic to it. This
file gives compact ones, which no single chart covers.

* `Riemannian.sectionalCurvature_congr_of_eventuallyEq`: the sectional curvature at a point
  depends only on the metric near the point.
* `Riemannian.Flat.IsFlatAtlas q`: the charts of a manifold `X` are local inverses of a map
  `q : E → X`, and through the charts `q` is locally a translation. Then `X` is a smooth manifold,
  the inner product of `E` is a smooth Riemannian metric on `X`, and its coordinate expression in
  every chart is the inner product of `E`.
* `Riemannian.Flat.IsTranslationQuotient q ε`: the map `q` is the quotient of `E` by a group of
  translations whose nonzero elements have norm at least `ε`; the inverses of `q` on small balls
  form a flat atlas.
* `Riemannian.Pinched.admits_torus`: the torus `ℝⁿ / ℤⁿ` admits a complete metric with all
  sectional curvatures `0`; so do the product of two circles, and the circle in dimension one.
-/

namespace Riemannian

open scoped Manifold ContDiff Topology
open Bundle
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Christoffel symbols at a point depend only on the metric near the point. -/
theorem christoffel_congr_of_eventuallyEq {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (h : g =ᶠ[𝓝 y] g') (u v : E) : christoffel g y u v = christoffel g' y u v := by
  unfold christoffel christoffelLower
  rw [h.fderiv_eq, h.eq_of_nhds]

/-- The curvature tensor at a point depends only on the metric near the point. -/
theorem curvature_congr_of_eventuallyEq {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (h : g =ᶠ[𝓝 y] g') (u v w : E) : curvature g y u v w = curvature g' y u v w := by
  have hΓ : ∀ v w, (fun z => christoffel g z v w) =ᶠ[𝓝 y] fun z => christoffel g' z v w :=
    fun v w => (eventually_eventually_nhds.2 h).mono fun z hz =>
      christoffel_congr_of_eventuallyEq hz v w
  unfold curvature
  rw [(hΓ v w).fderiv_eq, (hΓ u w).fderiv_eq]
  simp only [christoffel_congr_of_eventuallyEq h]

/-- The sectional curvature at a point depends only on the metric near the point. -/
theorem sectionalCurvature_congr_of_eventuallyEq {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {y : E}
    (h : g =ᶠ[𝓝 y] g') (u v : E) : sectionalCurvature g y u v = sectionalCurvature g' y u v := by
  unfold sectionalCurvature
  rw [curvature_congr_of_eventuallyEq h, h.eq_of_nhds]

end Locality

namespace Flat

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]

/-- The charts of `X` are local inverses of a map `q : E → X`, and through a chart `q` reads
locally as a translation. -/
structure IsFlatAtlas (q : E → X) : Prop where
  symm_eq : ∀ e ∈ atlas E X, ∀ x ∈ e.target, e.symm x = q x
  eventually_eq : ∀ e ∈ atlas E X, ∀ x₀, q x₀ ∈ e.source →
    ∀ᶠ x in 𝓝 x₀, e (q x) = e (q x₀) + (x - x₀)

variable {q : E → X}

/-- A transition map between two charts of a flat atlas has the identity as derivative. -/
theorem IsFlatAtlas.hasFDerivAt (hq : IsFlatAtlas q) {e e' : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) (he' : e' ∈ atlas E X) {z : X} (hz : z ∈ e.source)
    (hz' : z ∈ e'.source) :
    HasFDerivAt (e' ∘ e.symm) (ContinuousLinearMap.id ℝ E) (e z) := by
  have h1 : ∀ᶠ x in 𝓝 (e z), e.symm x = q x :=
    Filter.eventually_of_mem (e.open_target.mem_nhds (e.map_source hz)) (hq.symm_eq e he)
  have hqz : q (e z) = z := by
    rw [← hq.symm_eq e he _ (e.map_source hz), e.left_inv hz]
  have h2 := hq.eventually_eq e' he' (e z) (by rw [hqz]; exact hz')
  have h3 : (e' ∘ e.symm) =ᶠ[𝓝 (e z)] fun x => e' (q (e z)) + (x - e z) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [Function.comp_apply, hx1, hx2]
  refine HasFDerivAt.congr_of_eventuallyEq ?_ h3
  exact ((hasFDerivAt_id (e z)).sub_const (e z)).const_add _

/-- A space with a flat atlas is a smooth manifold: the transition maps are locally
translations. -/
theorem IsFlatAtlas.isManifold (hq : IsFlatAtlas q) : IsManifold 𝓘(ℝ, E) ∞ X := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ X fun e e' he he' => ?_
  intro x hx
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.inter_univ, Set.preimage_id, Function.comp_id, Function.id_comp] at hx ⊢
  have hx1 : x ∈ e.target := by
    have := hx.1
    simpa using this
  have hx2 : e.symm x ∈ e'.source := by
    have := hx.2
    simpa using this
  have h1 : ∀ᶠ y in 𝓝 x, e.symm y = q y :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hx1) (hq.symm_eq e he)
  have hqx : q x = e.symm x := (hq.symm_eq e he x hx1).symm
  have h2 := hq.eventually_eq e' he' x (by rw [hqx]; exact hx2)
  have h3 : (e.symm ≫ₕ e') =ᶠ[𝓝 x] fun y => e' (q x) + (y - x) := by
    filter_upwards [h1, h2] with y hy1 hy2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hy1, hy2]
  have h4 : ContDiffAt ℝ ∞ (fun y : E => e' (q x) + (y - x)) x :=
    contDiffAt_const.add (contDiffAt_id.sub contDiffAt_const)
  exact (h4.congr_of_eventuallyEq h3).contDiffWithinAt

/-- The inverse of a chart of a flat atlas has the identity as derivative. -/
theorem IsFlatAtlas.mfderiv_symm (hq : IsFlatAtlas q) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {y : E} (hy : y ∈ e.target) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y = ContinuousLinearMap.id ℝ E := by
  have hm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (ContinuousLinearMap.id ℝ E) := by
    refine ⟨e.symm.continuousAt hy, ?_⟩
    have := hq.hasFDerivAt he (chart_mem_atlas E (e.symm y)) (e.map_target hy)
      (mem_chart_source E (e.symm y))
    rw [e.right_inv hy] at this
    exact this.hasFDerivWithinAt
  exact hm.mfderiv

end Atlas

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] {q : E → X}

variable (E) in
/-- The inner product of `E` as a continuous bilinear form. -/
noncomputable def form : E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ

/-- The metric of a manifold `X` with a flat atlas whose inner product on each tangent space is
that of `E`. -/
noncomputable def metric [IsManifold 𝓘(ℝ, E) ∞ X] (hq : IsFlatAtlas q) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x) where
  inner _ := form E
  symm _ v w := (riemannianMetricVectorSpace E).symm 0 v w
  pos _ v hv := (riemannianMetricVectorSpace E).pos 0 v hv
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro p₀
    refine (Bundle.contMDiffAt_section p₀).2 ?_
    refine (contMDiffAt_const (c := form E)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E p₀).open_source.mem_nhds (mem_chart_source E p₀)] with p hp
    ext u v
    refine (Transport.trivializationAt_form_apply hp _ u v).trans ?_
    have hA : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p₀).symmL ℝ p =
        ContinuousLinearMap.id ℝ E := by
      rw [TangentBundle.symmL_trivializationAt_eq_core hp, tangentBundleCore_coordChange_achart]
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
      exact (hq.hasFDerivAt (chart_mem_atlas E p₀) (chart_mem_atlas E p) hp
        (mem_chart_source E p)).fderiv
    rw [hA]
    rfl

/-- In each chart of a flat atlas the coordinate expression of the metric is the inner product
of `E`. -/
theorem IsFlatAtlas.chartMetric_eq [IsManifold 𝓘(ℝ, E) ∞ X] (hq : IsFlatAtlas q)
    {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {y : E} (hy : y ∈ e.target) :
    chartMetric (metric hq).inner e y = form E := by
  unfold chartMetric
  simp only [hq.mfderiv_symm he hy]
  rfl

/-- A compact Hausdorff second countable space with a flat atlas admits a complete metric with
all sectional curvatures `0`. -/
theorem IsFlatAtlas.admits {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    {q : EuclideanSpace ℝ (Fin n) → X} (hq : IsFlatAtlas q) :
    AdmitsCompleteMetricWithCurvatureIn n X {0} := by
  have hm := hq.isManifold
  refine ⟨inferInstance, inferInstance, inferInstance, hm, metric hq,
    IsComplete.of_compactSpace _, ?_⟩
  intro e he y hy u v _
  have h : chartMetric (metric hq).inner e =ᶠ[𝓝 y] fun _ => form _ :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hy) fun z hz => hq.chartMetric_eq he hz
  rw [sectionalCurvature_congr_of_eventuallyEq h, Constant.sectionalCurvature_eq_zero]
  rfl

end Metric

section Quotient

variable {E : Type*} [NormedAddCommGroup E] {X : Type*} [TopologicalSpace X]

/-- The map `q : E → X` is the quotient of `E` by a group of translations: it is continuous,
open and onto, two distinct points with the same image are at distance at least `ε > 0`, and
two points with the same image keep the same image after a common translation. -/
structure IsTranslationQuotient (q : E → X) (ε : ℝ) : Prop where
  continuous : Continuous q
  isOpenMap : IsOpenMap q
  surjective : Function.Surjective q
  pos : 0 < ε
  eq_of_dist_lt : ∀ x y, q x = q y → dist x y < ε → x = y
  map_add : ∀ x y v, q x = q y → q (x + v) = q (y + v)

variable {q : E → X} {ε : ℝ}

/-- The quotient map is injective on each ball of radius `ε / 2`. -/
theorem IsTranslationQuotient.injOn (hq : IsTranslationQuotient q ε) (a : E) :
    Set.InjOn q (Metric.ball a (ε / 2)) := by
  intro x hx y hy hxy
  refine hq.eq_of_dist_lt x y hxy ?_
  have := dist_triangle_right x y a
  rw [Metric.mem_ball] at hx hy
  linarith

/-- The quotient map on the ball of radius `ε / 2` around `a`, as a local homeomorphism. -/
noncomputable def IsTranslationQuotient.ballMap (hq : IsTranslationQuotient q ε) (a : E) :
    OpenPartialHomeomorph E X :=
  OpenPartialHomeomorph.ofContinuousOpen
    (Set.InjOn.toPartialEquiv q (Metric.ball a (ε / 2)) (hq.injOn a))
    hq.continuous.continuousOn hq.isOpenMap Metric.isOpen_ball

/-- The atlas of `X` whose charts are the inverses of the quotient map on the balls of radius
`ε / 2`. -/
@[reducible] noncomputable def IsTranslationQuotient.chartedSpace
    (hq : IsTranslationQuotient q ε) : ChartedSpace E X where
  atlas := Set.range fun a => (hq.ballMap a).symm
  chartAt p := (hq.ballMap (Classical.choose (hq.surjective p))).symm
  mem_chart_source p := by
    have h := Classical.choose_spec (hq.surjective p)
    have h2 := (hq.ballMap (Classical.choose (hq.surjective p))).map_source
      (x := Classical.choose (hq.surjective p)) (Metric.mem_ball_self (half_pos hq.pos))
    rw [show ⇑(hq.ballMap (Classical.choose (hq.surjective p))) = q from rfl, h] at h2
    exact h2
  chart_mem_atlas p := Set.mem_range_self _

/-- The atlas of a quotient by a group of translations is flat. -/
theorem IsTranslationQuotient.isFlatAtlas [NormedSpace ℝ E] (hq : IsTranslationQuotient q ε) :
    @IsFlatAtlas E _ X _ hq.chartedSpace q := by
  let _ : ChartedSpace E X := hq.chartedSpace
  constructor
  · rintro _ ⟨a, rfl⟩ x _
    rfl
  · rintro _ ⟨b, rfl⟩ x₀ hx₀
    rw [OpenPartialHomeomorph.symm_source] at hx₀
    set y₀ := (hq.ballMap b).symm (q x₀) with hy₀
    have hy₀b : y₀ ∈ Metric.ball b (ε / 2) := (hq.ballMap b).map_target hx₀
    have hqy₀ : q y₀ = q x₀ := (hq.ballMap b).right_inv hx₀
    have hcont : ContinuousAt (fun x : E => y₀ + (x - x₀)) x₀ := by fun_prop
    have hmem : ∀ᶠ x in 𝓝 x₀, y₀ + (x - x₀) ∈ Metric.ball b (ε / 2) :=
      hcont.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hy₀b))
    filter_upwards [hmem] with x hx
    have h1 : q (y₀ + (x - x₀)) = q x := by
      rw [hq.map_add y₀ x₀ (x - x₀) hqy₀]
      congr 1
      abel
    rw [← h1]
    exact (hq.ballMap b).left_inv hx

end Quotient

section Torus

/-- The quotient map of `ℝⁿ` onto the torus `ℝⁿ / ℤⁿ`. -/
def torusMap (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

/-- The torus `ℝⁿ / ℤⁿ` is the quotient of `ℝⁿ` by a group of translations whose nonzero
elements have norm at least `1`. -/
theorem isTranslationQuotient_torusMap (n : ℕ) : IsTranslationQuotient (torusMap n) 1 where
  continuous := by
    refine continuous_pi fun i => ?_
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (EuclideanSpace.proj i).continuous
  isOpenMap := by
    have h1 : IsOpenMap (Pi.map fun (_ : Fin n) (t : ℝ) => (t : UnitAddCircle)) :=
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    exact h1.comp (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isOpenMap
  surjective := by
    intro p
    choose f hf using fun i => QuotientAddGroup.mk_surjective (p i)
    exact ⟨WithLp.toLp 2 f, funext hf⟩
  pos := one_pos
  eq_of_dist_lt := by
    intro x y hxy hd
    ext i
    have hi : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun hxy i
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hi
    have h1 : |x i - y i| < 1 := by
      have := PiLp.norm_apply_le (x - y) i
      rw [dist_eq_norm] at hd
      exact lt_of_le_of_lt this hd
    rw [← hk] at h1
    have hk0 : k = 0 := by
      simp only [zsmul_eq_mul, mul_one] at h1
      have : |k| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 this
    rw [hk0, zero_smul] at hk
    linarith
  map_add := by
    intro x y v hxy
    funext i
    have := congrFun hxy i
    simp only [torusMap] at this ⊢
    change ((x i + v i : ℝ) : UnitAddCircle) = ((y i + v i : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_add, this]

end Torus

end Flat

namespace Pinched

/-- The flat torus `ℝⁿ / ℤⁿ` admits a complete metric with all sectional curvatures `0`. -/
theorem admits_torus (n : ℕ) :
    AdmitsCompleteMetricWithCurvatureIn n (UnitAddTorus (Fin n)) {0} := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (UnitAddTorus (Fin n)) :=
    (Flat.isTranslationQuotient_torusMap n).chartedSpace
  exact (Flat.isTranslationQuotient_torusMap n).isFlatAtlas.admits

/-- The torus as a product of two circles admits a complete metric with all sectional
curvatures `0`. -/
theorem admits_circle_prod_circle :
    AdmitsCompleteMetricWithCurvatureIn 2 (Circle × Circle) {0} :=
  admits_of_homeomorph (admits_torus 2)
    ((Homeomorph.piFinTwo fun _ => UnitAddCircle).trans
      ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
        (AddCircle.homeomorphCircle one_ne_zero)))

/-- In dimension one there are no planes: a space that admits a complete metric admits one for
every set of curvatures. -/
theorem admits_one_of_admits_one {X : Type*} [TopologicalSpace X] {K : Set ℝ}
    (h : AdmitsCompleteMetricWithCurvatureIn 1 X K) (L : Set ℝ) :
    AdmitsCompleteMetricWithCurvatureIn 1 X L := by
  obtain ⟨h1, h2, c, m, g, hc, -⟩ := h
  refine ⟨h1, h2, c, m, g, hc, fun e _ y _ u v huv => ?_⟩
  have hle := huv.fintype_card_le_finrank
  simp at hle

/-- The circle admits a complete metric: in dimension one every set of curvatures is allowed,
even the empty one. -/
theorem admits_circle : AdmitsCompleteMetricWithCurvatureIn 1 Circle ∅ :=
  admits_one_of_admits_one (admits_of_homeomorph (admits_torus 1)
    ((Homeomorph.funUnique (Fin 1) UnitAddCircle).trans
      (AddCircle.homeomorphCircle one_ne_zero))) ∅

end Pinched

end Riemannian
