/-
Tests for knot exteriors as sutured manifolds.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Capping
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Exterior
import Canon.Lemmas.Knot.OpenBookSeifert
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AttachedProduct
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameCapping
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertFibre
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.Sutured.SolidTorus.Winding
import Canon.Sutured.Basic.Sanity
import Canon.Sutured.KnotExterior
import Canon.Sutured.Models.SolidTorusClosure
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for knot exteriors and capped Seifert surfaces

The solid torus with two meridional sutures is the exterior of the great circle, and every knot of
a closed oriented 3-manifold has such an exterior.  The solid torus is not so by a map that reverses
orientation or has no second derivative, nor by a double covering, the ball with one suture is no
knot exterior, and in an exterior with the standard torus as boundary no suture is a longitude.  An
exterior meets every component of the 3-manifold.  A closure by an annulus attaches the product of a
punctured torus and the circle to the exterior.

In the closure of that solid torus on the three-torus the longitude is dual to the hemisphere
capped off by a radial segment of the annulus; the dual of the closure, the square and the
conjugate of the longitude, and the same longitude for the opposite hemisphere are not.  In every
closed oriented 3-manifold a map of the complement of a knot to the circle with a Seifert surface as
regular fibre extends over a closure by an annulus to a dual of the surface capped off.  A surface
capped off is closed and has one handle more than the Seifert surface, and its dual is unique up to
homotopy; a function that runs over `1` with speed zero is no dual.
-/

namespace Sutured.KnotExteriorSanity

open scoped Manifold ContDiff
open Set Metric unitInterval
open GaugeAnalysis GaugeAnalysis.KnotExterior GaugeAnalysis.KnotClosure FurtherProofs.InstantonKnot

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z]

/-- The 3-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Example. The solid torus `x₀² + x₁² ≤ 1/2` with the sutures `(x₀, x₁) = ± (1/√2, 0)` is the
exterior of the great circle with two meridional sutures. -/
theorem isKnotExterior_solidTorus :
    SolidTorus.sutures.IsKnotExterior Knot.SphereTube.greatCircle SolidTorus.val :=
  ⟨Knot.SphereTube.tube 0, SolidTorus.isEmbedding_val, SolidTorus.contMDiff_val,
    SolidTorus.preserves_val, SolidTorus.range_val_eq_exterior, rfl, rfl,
    fun i => ⟨SolidTorus.meridianAngle i, SolidTorus.image_suture i⟩⟩

/-- Example. Every knot of a closed oriented 3-manifold has an exterior with two meridional
sutures. -/
theorem exists_isKnotExterior {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1) :
    ∃ (T : Knot.Tube K) (γ : SuturedManifold (shellOrientation T oZ)),
      γ.IsKnotExterior K KnotExterior.Shell.val oZ := by
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace oZ
  exact ⟨T, meridianSutures T oZ hT, isKnotExterior_meridianSutures hT⟩

/-- Property. A closure of the exterior by an annulus is the exterior with `S × S¹` attached, for a
surface `S` of genus one with one boundary circle: the circles `{p} × S¹` go to meridians of the
knot and the boundary of `S` to longitudes. -/
theorem exists_closure_attached {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    (oZ : Manifold.Orientation (𝓡 3) Z) (K : Knot.Link (𝓡 3) Z 1) :
    ∃ (T T' : Knot.Tube K) (γ : SuturedManifold (shellOrientation T oZ))
      (oY : Manifold.Orientation (𝓡 3) (Closed T)) (C : γ.Closure oY) (S : Set (Circle × Circle))
      (δ : Circle → S) (i : T'.exterior → Closed T) (k : S × Circle → Closed T),
      γ.IsKnotExterior K KnotExterior.Shell.val oZ ∧ C.genusT = 0 ∧ Surface.IsOfType S 1 1 0 ∧
        range δ = TopManifold.boundary 2 S ∧ Topology.IsEmbedding i ∧
        (∀ x h, C.inclM x = i ⟨KnotExterior.Shell.val x, h⟩) ∧ Topology.IsEmbedding k ∧
        range i ∪ range k = univ ∧ range i ∩ range k = k '' (range δ ×ˢ univ) ∧
        ∀ t (z : Circle) h, i ⟨T' 0 (t, z), h⟩ = k (δ (Circle.exp t), z) := by
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace oZ
  obtain ⟨oY, hY⟩ := exists_orientation T oZ
  exact ⟨T, _, meridianSutures T oZ hT, oY, annulusClosure hT hY, _, puncturedTorusCircle,
    thinExterior T, attachedProduct T, isKnotExterior_meridianSutures hT, rfl,
    isOfType_puncturedTorus, range_puncturedTorusCircle, isEmbedding_thinExterior T,
    fun x hx => inclM_eq_thinExterior T x hx, (isClosedEmbedding_attachedProduct T).isEmbedding,
    range_thinExterior_union T, range_thinExterior_inter T, thinExterior_apply T⟩

/-- Non-example. Followed by a reflection, the same map still has the exterior of the great circle
as image and sends the sutures to meridians, but it reverses orientation. -/
theorem not_isKnotExterior_reflect :
    ¬ SolidTorus.sutures.IsKnotExterior Knot.SphereTube.greatCircle
      (Braid.reflectDiffeomorph ∘ SolidTorus.val) := by
  rintro ⟨T, -, -, ho, -⟩
  obtain ⟨x⟩ : Nonempty SolidTorus := ⟨SolidTorus.collar 0 (1, 0)⟩
  have hrev := (Braid.reflectDiffeomorph_reverses (SolidTorus.val x)).comp
    (SolidTorus.preserves_val x)
    ((Braid.reflectDiffeomorph.contMDiff_toFun _).mdifferentiableAt (by simp))
    ((SolidTorus.contMDiff_val x).mdifferentiableAt (by simp))
  exact (ho x).not_neg hrev

/-- Non-example. The double covering `(z, w) ↦ (z, w² / |w|)` of the solid torus by itself is a
local diffeomorphism with the exterior of the great circle as image, but it is not injective. -/
theorem not_isKnotExterior_double (f : SolidTorus → S3)
    (hf : ∀ p, (f p).1 = !₂[p.ambient 0, p.ambient 1,
      (p.ambient 2 ^ 2 - p.ambient 3 ^ 2) / √(p.ambient 2 ^ 2 + p.ambient 3 ^ 2),
      2 * p.ambient 2 * p.ambient 3 / √(p.ambient 2 ^ 2 + p.ambient 3 ^ 2)]) :
    ¬ SolidTorus.sutures.IsKnotExterior Knot.SphereTube.greatCircle f := by
  rintro ⟨-, hj, -⟩
  have h : f (SolidTorus.collar 0 (1, 0)) = f (SolidTorus.collar 0 (Circle.exp Real.pi, 0)) :=
    Subtype.ext (by rw [hf, hf]; simp [SolidTorus.collarPoint])
  have h1 := congrArg (fun p : SolidTorus => p.ambient 2) (hj.injective h)
  simp [SolidTorus.collarPoint] at h1
  have h2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  linarith

/-- Non-example. Turning the last two coordinates by the angle `x₁ |x₁|` keeps the image and the
sutures, but has no second derivative. -/
theorem not_isKnotExterior_turn (f : SolidTorus → S3)
    (hf : ∀ p, (f p).1 = !₂[p.ambient 0, p.ambient 1,
      Real.cos (p.ambient 1 * |p.ambient 1|) * p.ambient 2 -
        Real.sin (p.ambient 1 * |p.ambient 1|) * p.ambient 3,
      Real.sin (p.ambient 1 * |p.ambient 1|) * p.ambient 2 +
        Real.cos (p.ambient 1 * |p.ambient 1|) * p.ambient 3]) :
    ¬ SolidTorus.sutures.IsKnotExterior Knot.SphereTube.greatCircle f := by
  rintro ⟨-, -, hj, -⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (f (SolidTorus.collar 0 (1, t))).1 3 :=
    (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
      (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (hj.comp
        ((SolidTorus.contMDiff_collar 0).comp (contMDiff_const.prodMk contMDiff_id)))))
  have e : ∀ t : ℝ, √2 * (f (SolidTorus.collar 0 (1, t))).1 3 =
      Real.sin (t * |t| / (2 * (1 + t ^ 2))) := fun t => by
    have h : (√(1 + t ^ 2))⁻¹ * (√(1 + t ^ 2))⁻¹ = (1 + t ^ 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have h2 : (√2)⁻¹ * (√2)⁻¹ = 2⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have ha : (√2)⁻¹ * (t * (√(1 + t ^ 2))⁻¹) * |(√2)⁻¹ * (t * (√(1 + t ^ 2))⁻¹)| =
        t * |t| / (2 * (1 + t ^ 2)) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (√2)⁻¹),
        abs_of_pos (by positivity : 0 < (√(1 + t ^ 2))⁻¹), div_eq_mul_inv, mul_inv, ← h, ← h2]
      ring
    rw [hf]
    simp only [SolidTorus.ambient_collar, SolidTorus.collarPoint, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val, ha]
    field_simp
    simp
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.sin (t * |t| / (2 * (1 + t ^ 2))) := by
    simpa only [e] using (contDiff_const (c := √2)).mul h1
  have h3 : ContDiffAt ℝ 2 (fun t : ℝ => t * |t|) 0 := by
    refine ContDiffAt.congr_of_eventuallyEq (f := fun t : ℝ => 2 * (1 + t ^ 2) *
      Real.arcsin (Real.sin (t * |t| / (2 * (1 + t ^ 2))))) (ContDiffAt.mul (by fun_prop) <|
        ContDiffAt.comp (g := Real.arcsin) (0 : ℝ)
          (Real.contDiffAt_arcsin (by simp) (by simp))
          (h2.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt)
      (.of_forall fun t => ?_)
    have h0 : |t * |t| / (2 * (1 + t ^ 2))| ≤ 1 := by
      rw [abs_div, abs_mul, abs_abs, abs_mul_abs_self, abs_of_pos (by positivity),
        div_le_one (by positivity)]
      nlinarith [sq_nonneg t]
    have hp := Real.pi_gt_three
    beta_reduce
    rw [Real.arcsin_sin (by linarith [(abs_le.1 h0).1]) (by linarith [(abs_le.1 h0).2])]
    field_simp
  have h4 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t :=
    hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (g := fun t : ℝ => 2 * |t|) (fun t ht => by
      refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).congr_deriv ?_
      rw [one_mul, id, self_mul_sign, two_mul]) (by fun_prop) (by fun_prop)
  have h5 := ((h3.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const (1 : ℝ))
  refine not_differentiableAt_abs_zero (((h5.congr_of_eventuallyEq (f₁ := fun t => 2 * |t|)
    (.of_forall fun t => ?_)).const_mul 2⁻¹).congr_of_eventuallyEq (.of_forall fun t => ?_))
  · exact (h4 t).deriv.symm
  · simp

/-- Non-example. The ball with one suture is the exterior of no knot. -/
theorem not_isKnotExterior_ball (K : Knot.Link (𝓡 3) S3 1) (j : Manifold.ClosedBall 3 → S3) :
    ¬ Test.ballSutured.IsKnotExterior K j := by
  rintro ⟨T, -, -, -, -, hn, -⟩
  exact absurd (show (1 : ℕ) = 2 from hn) (by norm_num)

/-- Property. A knot does not meet its exterior. -/
theorem disjoint_knot {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} (h : γ.IsKnotExterior K j oZ) (t : ℝ) :
    K 0 t ∉ range j := by
  obtain ⟨T, -, -, -, hr, -⟩ := h
  rw [hr, ← T.core 0 t]
  exact fun hx => hx (mem_iUnion.2 ⟨0, (t, 0), ⟨trivial, mem_ball_self one_pos⟩, rfl⟩)

/-- Property. The exterior and a tube about the knot fill the manifold, so that the exterior meets
every component of it. -/
theorem connectedComponent_inter_range {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} (h : γ.IsKnotExterior K j oZ) (z : Z) :
    (connectedComponent z ∩ range j).Nonempty := by
  obtain ⟨T, -, -, -, hr, -⟩ := h
  by_cases hz : z ∈ range j
  · exact ⟨z, mem_connectedComponent, hz⟩
  rw [hr, Knot.Tube.exterior, notMem_compl_iff] at hz
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hz
  have h1 : IsPreconnected (range (T i)) :=
    isPreconnected_range (T.contMDiff i).continuous
  refine ⟨T i (0, 1), h1.subset_connectedComponent (mem_range_self _) (mem_range_self _), ?_⟩
  rw [hr]
  intro hx
  obtain ⟨k, ⟨s, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hx
  simp [(T.injective e).2.1] at hv

/-- Non-example. The solid torus is not the exterior of a knot that runs inside it. -/
theorem not_isKnotExterior_of_mem (K : Knot.Link (𝓡 3) S3 1) (t : ℝ) (x : SolidTorus)
    (hK : K 0 t = x.val) : ¬ SolidTorus.sutures.IsKnotExterior K SolidTorus.val :=
  fun h => disjoint_knot h t (hK ▸ mem_range_self x)

/-- Property. Both parts `R₊` and `R₋` of a knot exterior are inhabited, and there are no tori. -/
theorem rPlus_rMinus_nonempty {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} (h : γ.IsKnotExterior K j oZ) :
    γ.rPlus.Nonempty ∧ γ.rMinus.Nonempty ∧ γ.tori = ∅ := by
  obtain ⟨T, -, -, -, -, hn, ht, -⟩ := h
  let i : Fin γ.numAnnuli := ⟨0, by omega⟩
  exact ⟨⟨_, (γ.mem_rPlus_iff i (1, 1)).2 le_rfl⟩, ⟨_, (γ.mem_rMinus_iff i (1, -1)).2 le_rfl⟩, ht⟩

/-- The part of a point in the plane of the first two coordinates. -/
def firstPair (x : S3) : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩

theorem continuous_firstPair : Continuous firstPair :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val).prodMk
    ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.comp
      continuous_subtype_val))

/-- A tube with the standard exterior has its closed solid torus away from the core of that
exterior. -/
theorem firstPair_ne_zero {T : Knot.Tube Knot.SphereTube.greatCircle}
    (hT : T.exterior = (Knot.SphereTube.tube 0).exterior) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    firstPair (T 0 (t, w)) ≠ 0 := by
  have hopen : T.openTube = (Knot.SphereTube.tube 0).openTube := compl_injective hT
  have hcl : T 0 (t, w) ∈ closure T.openTube := by
    have hc : Continuous fun v : ℂ => T 0 (t, v) :=
      (T.contMDiff 0).continuous.comp (continuous_const.prodMk continuous_id)
    refine map_mem_closure (f := fun v : ℂ => T 0 (t, v)) hc (s := ball 0 1) ?_ fun v hv =>
      mem_iUnion.2 ⟨0, (t, v), ⟨trivial, hv⟩, rfl⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact mem_closedBall_zero_iff.2 hw
  rw [hopen, Surgery.Unknot.openTube_tube_zero] at hcl
  have hle : (T 0 (t, w)).1 2 ^ 2 + (T 0 (t, w)).1 3 ^ 2 ≤ 1 / 2 := by
    refine closure_minimal (t := {y : S3 | y.1 2 ^ 2 + y.1 3 ^ 2 ≤ 1 / 2})
      (fun y (hy : y.1 2 ^ 2 + y.1 3 ^ 2 < 1 / 2) => hy.le) ?_ hcl
    exact isClosed_le (by fun_prop) continuous_const
  intro h0
  have h0' : (T 0 (t, w)).1 0 = 0 ∧ (T 0 (t, w)).1 1 = 0 :=
    ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
  have hn : ‖(T 0 (t, w)).1‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 (T 0 (t, w)).2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn
  simp [h0'.1, h0'.2] at hn
  linarith

/-- The angle in the first plane of a point of the closed solid torus. -/
def longitudeAngle {T : Knot.Tube Knot.SphereTube.greatCircle}
    (hT : T.exterior = (Knot.SphereTube.tube 0).exterior) (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Circle :=
  ⟨firstPair (T 0 (t, w)) / ‖firstPair (T 0 (t, w))‖, by
    simp [Submonoid.unitSphere, firstPair_ne_zero hT t hw]⟩

/-- Property. In a knot exterior whose boundary is the standard torus no suture is a longitude
circle of the standard tube: a longitude does not bound a disc in the solid torus. -/
theorem suture_ne_longitude {γ : SuturedManifold o} {j : M → S3}
    (h : γ.IsKnotExterior Knot.SphereTube.greatCircle j)
    (hj : range j = (Knot.SphereTube.tube 0).exterior) (i : Fin γ.numAnnuli) (w₀ : ℂ) :
    j '' range (γ.suture i) ≠ (fun t => Knot.SphereTube.tube 0 0 (t, w₀)) '' univ := by
  obtain ⟨T, -, -, -, hr, -, -, hs⟩ := h
  obtain ⟨t₀, ht⟩ := hs i
  have hT : T.exterior = (Knot.SphereTube.tube 0).exterior := hr.symm.trans hj
  intro heq
  have hw1 : ∀ (s : I) (z : Circle), ‖((s : ℝ) : ℂ) * (z : ℂ)‖ ≤ 1 := fun s z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact s.2.2
  let H : C(I × Circle, Circle) :=
    ⟨fun p => longitudeAngle hT t₀ (((p.1 : ℝ) : ℂ) * (p.2 : ℂ)) (hw1 p.1 p.2), by
      refine Continuous.subtype_mk ?_ _
      have hc : Continuous fun p : I × Circle =>
          firstPair (T 0 (t₀, ((p.1 : ℝ) : ℂ) * (p.2 : ℂ))) :=
        continuous_firstPair.comp ((T.contMDiff 0).continuous.comp (continuous_const.prodMk
          ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp continuous_snd))))
      exact hc.div (Complex.continuous_ofReal.comp hc.norm) fun p => by
        simpa using firstPair_ne_zero hT t₀ (hw1 p.1 p.2)⟩
  have hH : ∀ (s : I) (z : Circle), (H (s, z) : ℂ) =
      firstPair (T 0 (t₀, ((s : ℝ) : ℂ) * (z : ℂ))) /
        ‖firstPair (T 0 (t₀, ((s : ℝ) : ℂ) * (z : ℂ)))‖ := fun _ _ => rfl
  obtain ⟨a, ha⟩ := Circle.exp_surjective (H (0, 1))
  have h0 : ∀ z, H (0, z) = Circle.exp ((ContinuousMap.const Circle a) z) := fun z => by
    rw [ContinuousMap.const_apply, ha]
    refine Circle.ext ?_
    rw [hH, hH]
    simp
  let G := Circle.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const Circle a) h0
  have hG : ∀ q, Circle.exp (G q) = H q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h0)
  have hinj : Function.Injective fun z : Circle => G (1, z) := by
    intro z z' hz
    have hzz : H (1, z) = H (1, z') := by rw [← hG, ← hG]; exact congrArg Circle.exp hz
    have hmem : ∀ z : Circle, ∃ t, Knot.SphereTube.tube 0 0 (t, w₀) = T 0 (t₀, (z : ℂ)) := by
      intro z
      have hz : T 0 (t₀, (z : ℂ)) ∈ j '' range (γ.suture i) :=
        ht ▸ ⟨(t₀, (z : ℂ)), ⟨rfl, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)⟩, rfl⟩
      rw [heq] at hz
      obtain ⟨t, -, ht'⟩ := hz
      exact ⟨t, ht'⟩
    obtain ⟨t, et⟩ := hmem z
    obtain ⟨t', et'⟩ := hmem z'
    have hfp : ∀ t : ℝ, firstPair (Knot.SphereTube.tube 0 0 (t, w₀)) =
        ((Knot.SphereTube.rho (t, w₀))⁻¹ : ℝ) * (Circle.exp t : ℂ) := fun t => by
      show (⟨Knot.SphereTube.tubeFun 0 (t, w₀) 0, Knot.SphereTube.tubeFun 0 (t, w₀) 1⟩ : ℂ) = _
      apply Complex.ext <;>
        simp [Knot.SphereTube.tubeFun_apply_zero, Knot.SphereTube.tubeFun_apply_one,
          Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hpt : ∀ (t : ℝ) (z : Circle), Knot.SphereTube.tube 0 0 (t, w₀) = T 0 (t₀, (z : ℂ)) →
        (H (1, z) : ℂ) = Circle.exp t := fun t z e => by
      have hp : 0 < (Knot.SphereTube.rho (t, w₀))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
      rw [hH, show ((((1 : I) : ℝ) : ℂ) * (z : ℂ)) = z by simp, ← e, hfp, norm_mul,
        Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le,
        mul_div_cancel_left₀ _ (by exact_mod_cast hp.ne')]
    have he : Circle.exp t = Circle.exp t' :=
      Circle.ext ((hpt t z et).symm.trans ((congrArg Subtype.val hzz).trans (hpt t' z' et')))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hT' : T 0 (t₀, (z : ℂ)) = T 0 (t₀, (z' : ℂ)) := by
      rw [← et, ← et']
      refine Subtype.ext ?_
      show Knot.SphereTube.tubeFun 0 (t, w₀) = Knot.SphereTube.tubeFun 0 (t', w₀)
      have hc : Real.cos t = Real.cos t' := by
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
          congrArg (fun c : Circle => (c : ℂ).re) he
      have hsn : Real.sin t = Real.sin t' := by
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
          congrArg (fun c : Circle => (c : ℂ).im) he
      ext k
      fin_cases k <;> simp [Knot.SphereTube.tubeFun_apply_zero, Knot.SphereTube.tubeFun_apply_one,
        Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.tubeFun_apply_three, hc, hsn,
        Knot.SphereTube.twist, Knot.SphereTube.rho]
    exact Circle.ext (T.disc_eq_of_apply_eq hT')
  -- a continuous function on the circle takes one value at two opposite points
  set d : Circle → ℝ := fun z => G (1, z) - G (1, z * Circle.exp Real.pi) with hd
  have hdc : Continuous d :=
    ((map_continuous G).comp (continuous_const.prodMk continuous_id)).sub
      ((map_continuous G).comp (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hanti : d (Circle.exp Real.pi) = -d 1 := by
    have e : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    simp [hd, e]
  have : ConnectedSpace Circle := inferInstance
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range d := by
    rcases le_total (d 1) 0 with h1 | h1
    · exact intermediate_value_univ 1 (Circle.exp Real.pi) hdc
        ⟨h1, by rw [hanti]; linarith⟩
    · exact intermediate_value_univ (Circle.exp Real.pi) 1 hdc
        ⟨by rw [hanti]; linarith, h1⟩
  have e := congrArg (fun w : Circle => ((z⁻¹ * w : Circle) : ℂ))
    (hinj (sub_eq_zero.1 hz : G (1, z) = G (1, z * Circle.exp Real.pi)))
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at e
  norm_num at e

/-- Example. The hemisphere `x₃ = 0`, `x₂ ≥ 0`, which the great circle bounds, meets the standard
tube in radii, and the whole sphere does not. -/
theorem meetsTubeInRadii_hemisphere :
    SuturedManifold.MeetsTubeInRadii (Knot.SphereTube.tube 0)
        {x : S3 | x.1 3 = 0 ∧ 0 ≤ x.1 2} ∧
      ¬ SuturedManifold.MeetsTubeInRadii (Knot.SphereTube.tube 0) (univ : Set S3) := by
  constructor
  · refine ⟨fun _ => 1, continuous_const, fun _ => rfl, fun t w _ => ?_⟩
    have hp : 0 < (Knot.SphereTube.rho (t, w))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
    have e3 : (Knot.SphereTube.tube 0 0 (t, w) : EuclideanSpace ℝ (Fin 4)) 3 =
        (Knot.SphereTube.rho (t, w))⁻¹ * w.im := by
      show Knot.SphereTube.tubeFun 0 (t, w) 3 = _
      simp [Knot.SphereTube.tubeFun_apply_three, Knot.SphereTube.twist]
    have e2 : (Knot.SphereTube.tube 0 0 (t, w) : EuclideanSpace ℝ (Fin 4)) 2 =
        (Knot.SphereTube.rho (t, w))⁻¹ * w.re := by
      show Knot.SphereTube.tubeFun 0 (t, w) 2 = _
      simp [Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.twist]
    simp only [mem_ofPred_eq, e2, e3, mul_eq_zero, hp.ne', false_or, mul_nonneg_iff_of_pos_left hp,
      Circle.coe_one, mul_one]
    constructor
    · rintro ⟨him, hre⟩
      have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [hw, Complex.norm_real, Real.norm_of_nonneg hre]
    · intro e
      rw [e]
      simp
  · rintro ⟨σ₀, -, -, hσ⟩
    have h1 := (hσ 0 1 (by simp)).1 trivial
    have h2 := (hσ 0 (-1) (by simp)).1 trivial
    simp at h1 h2
    exact absurd (h1.trans h2.symm) (by norm_num)

/-- Example. The twisted tube meets the same hemisphere in radii that turn once against the
twist, as the longitude of a Seifert surface does. -/
theorem meetsTubeInRadii_twisted :
    SuturedManifold.MeetsTubeInRadii (Knot.SphereTube.tube 1)
      {x : S3 | x.1 3 = 0 ∧ 0 ≤ x.1 2} := by
  refine ⟨fun t => Circle.exp (-t), (map_continuous Circle.exp).comp continuous_neg,
    fun t => ?_, fun t w _ => ?_⟩
  · show Circle.exp (-(t + 2 * Real.pi)) = Circle.exp (-t)
    rw [neg_add, ← sub_eq_add_neg, Circle.exp_sub_two_pi]
  have hp : 0 < (Knot.SphereTube.rho (t, w))⁻¹ := inv_pos.2 (Knot.SphereTube.rho_pos _)
  have hu : Knot.SphereTube.twist 1 (t, w) = (Circle.exp t : ℂ) * w := by
    simp [Knot.SphereTube.twist, Circle.coe_exp]
  set u := (Circle.exp t : ℂ) * w with hu'
  have e3 : (Knot.SphereTube.tube 1 0 (t, w) : EuclideanSpace ℝ (Fin 4)) 3 =
      (Knot.SphereTube.rho (t, w))⁻¹ * u.im := by
    show Knot.SphereTube.tubeFun 1 (t, w) 3 = _
    rw [Knot.SphereTube.tubeFun_apply_three, hu]
  have e2 : (Knot.SphereTube.tube 1 0 (t, w) : EuclideanSpace ℝ (Fin 4)) 2 =
      (Knot.SphereTube.rho (t, w))⁻¹ * u.re := by
    show Knot.SphereTube.tubeFun 1 (t, w) 2 = _
    rw [Knot.SphereTube.tubeFun_apply_two, hu]
  simp only [mem_ofPred_eq, e2, e3, mul_eq_zero, hp.ne', false_or, mul_nonneg_iff_of_pos_left hp,
    Circle.exp_neg, Circle.coe_inv]
  rw [← div_eq_mul_inv, eq_div_iff (Circle.coe_ne_zero _), mul_comm w, ← hu']
  have hn : ‖u‖ = ‖w‖ := by rw [hu', norm_mul, Circle.norm_coe, one_mul]
  rw [← hn]
  constructor
  · rintro ⟨him, hre⟩
    have hu0 : u = (u.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hu0, Complex.norm_real, Real.norm_of_nonneg hre]
  · intro e
    rw [e]
    simp

/-- Property. A surface has at most one radius at each point of the core, so that the radii repeat
after a turn: only their continuity has to be asked for. -/
theorem meetsTubeInRadii_iff {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K) {F : Set S3} :
    SuturedManifold.MeetsTubeInRadii T F ↔ ∃ u : ℝ → Circle, Continuous u ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = (‖w‖ : ℂ) * (u t : ℂ)) := by
  refine ⟨fun ⟨u, hc, _, h⟩ => ⟨u, hc, h⟩, fun ⟨u, hc, h⟩ => ⟨u, hc, fun t => Circle.ext ?_, h⟩⟩
  have h1 := (h (t + 2 * Real.pi) (u t : ℂ) (Circle.norm_coe _).le).1
    (by rw [T.periodic]
        exact (h t (u t : ℂ) (Circle.norm_coe _).le).2 (by simp [Circle.norm_coe]))
  simpa [Circle.norm_coe] using h1.symm

/-- Non-example. Radii that jump to the other side of the core are no surface. -/
theorem not_meetsTubeInRadii_jump :
    ¬ SuturedManifold.MeetsTubeInRadii (Knot.SphereTube.tube 0)
      {x : S3 | x.1 3 = 0 ∧ (0 ≤ x.1 1 ∧ 0 ≤ x.1 2 ∨ x.1 1 < 0 ∧ x.1 2 ≤ 0)} := by
  rintro ⟨u, hc, -, hu⟩
  have e (t x : ℝ) (hx : |x| = 1) (h : 0 ≤ Real.sin t ∧ 0 ≤ x ∨ Real.sin t < 0 ∧ x ≤ 0) :
      (u t : ℂ) = x := by
    have hp := inv_pos.2 (Knot.SphereTube.rho_pos (t, (x : ℂ)))
    have h1 := (hu t x (by simp [hx])).1 ⟨by
      show Knot.SphereTube.tubeFun 0 (t, x) 3 = 0
      simp [Knot.SphereTube.tubeFun_apply_three, Knot.SphereTube.twist], by
      show 0 ≤ Knot.SphereTube.tubeFun 0 (t, x) 1 ∧ 0 ≤ Knot.SphereTube.tubeFun 0 (t, x) 2 ∨
        Knot.SphereTube.tubeFun 0 (t, x) 1 < 0 ∧ Knot.SphereTube.tubeFun 0 (t, x) 2 ≤ 0
      rw [Knot.SphereTube.tubeFun_apply_one, Knot.SphereTube.tubeFun_apply_two,
        show (Knot.SphereTube.twist 0 (t, (x : ℂ))).re = x by simp [Knot.SphereTube.twist]]
      exact h.imp (And.imp (mul_nonneg hp.le) (mul_nonneg hp.le))
        (And.imp (mul_neg_of_pos_of_neg hp) (mul_nonpos_of_nonneg_of_nonpos hp.le))⟩
    simpa [hx] using h1.symm
  obtain ⟨t, ht⟩ := intermediate_value_univ (-(Real.pi / 2)) (Real.pi / 2)
    (Complex.continuous_re.comp (continuous_subtype_val.comp hc))
    (show (0 : ℝ) ∈ Icc (u (-(Real.pi / 2)) : ℂ).re (u (Real.pi / 2) : ℂ).re by
      rw [e _ (-1) (by simp) (.inr (by simp)), e _ 1 (by simp) (.inl (by simp))]
      simp)
  change (u t : ℂ).re = 0 at ht
  rcases le_or_gt 0 (Real.sin t) with h | h
  · rw [e t 1 (by simp) (.inl ⟨h, zero_le_one⟩)] at ht
    simp at ht
  · rw [e t (-1) (by simp) (.inr ⟨h, by simp⟩)] at ht
    simp at ht

/-- Property. A surface that meets a tube in radii contains the knot. -/
theorem core_mem_of_meetsTubeInRadii {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K) {F : Set S3}
    (h : SuturedManifold.MeetsTubeInRadii T F) (t : ℝ) : K 0 t ∈ F := by
  obtain ⟨s, -, -, hs⟩ := h
  rw [← T.core 0 t]
  exact (hs t 0 (by simp)).2 (by simp)

/-- The hemisphere `x₃ = 0`, `x₂ ≥ 0`. -/
def hemisphere : Set S3 := {x | x.1 3 = 0 ∧ 0 ≤ x.1 2}

/-- The segment across the annulus over the angle `1`. -/
def segment : C(unitInterval, Circle × unitInterval) :=
  ⟨fun s => ((1 : Circle), s), continuous_const.prodMk continuous_id⟩

theorem isEmbedding_segment : Topology.IsEmbedding segment :=
  (segment.continuous.isClosedEmbedding fun _ _ h => congrArg Prod.snd h).isEmbedding

/-- The longitude is one exactly on the hemisphere. -/
theorem longitude_eq_one_iff (x : SolidTorus) :
    SolidTorus.longitude x = 1 ↔ x.val ∈ hemisphere := by
  have hpos := SolidTorus.sq_two_add_sq_three_pos x
  have hs := Real.sqrt_pos.2 hpos
  show _ ↔ x.ambient 3 = 0 ∧ 0 ≤ x.ambient 2
  rw [← Circle.coe_inj, Circle.coe_one, Complex.ext_iff]
  show (x.ambient 2 / _ = _ ∧ -(SolidTorus.side 1 * x.ambient 3) / _ = _) ↔ _
  simp only [SolidTorus.side, Fin.reduceEq, ↓reduceIte, neg_mul, one_mul, neg_neg,
    Complex.one_re, Complex.one_im, div_eq_iff hs.ne', zero_mul]
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨h3, h2 ▸ hs.le⟩
  · rintro ⟨h3, h2⟩
    exact ⟨by rw [h3, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h2], h3⟩

/-- A continuous function that differs from the identity by integers differs by a constant. -/
theorem add_one_of_exp_eq {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ s, ∃ n : ℤ, φ s = s + n) (s : ℝ) : φ (s + 1) = φ s + 1 := by
  choose n hn using h
  have hn' : (fun s => (n s : ℝ)) = fun s => φ s - s := funext fun s => by rw [hn]; ring
  have hc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    show Continuous fun s => (n s : ℝ)
    rw [hn']
    exact hφ.sub continuous_id
  rw [hn, hn, PreconnectedSpace.constant inferInstance hc (x := s + 1) (y := s)]
  ring

/-- Example. The longitude of the solid torus turns once, positively, around the meridians of
the standard tube. -/
theorem turnsPositively_longitude :
    SuturedManifold.TurnsPositively (Knot.SphereTube.tube 0) SolidTorus.val
      (fun x => (SolidTorus.direction 1 x : ℂ)) := by
  intro t₀ c φ hφ hc hθ
  refine add_one_of_exp_eq hφ (fun s => ?_)
  have hl : SolidTorus.longitude (c s) = Circle.exp (2 * Real.pi * s) := by
    set w := Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) with hw
    have hp := inv_pos.2 (Knot.SphereTube.rho_pos (t₀, w))
    have hw1 : w.re ^ 2 + w.im ^ 2 = 1 := by
      rw [hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
    have e2 : (c s).ambient 2 = (Knot.SphereTube.rho (t₀, w))⁻¹ * w.re := by
      show ((c s).val : EuclideanSpace ℝ (Fin 4)) 2 = _
      rw [hc s]
      show Knot.SphereTube.tubeFun 0 (t₀, w) 2 = _
      simp [Knot.SphereTube.tubeFun_apply_two, Knot.SphereTube.twist]
    have e3 : (c s).ambient 3 = (Knot.SphereTube.rho (t₀, w))⁻¹ * w.im := by
      show ((c s).val : EuclideanSpace ℝ (Fin 4)) 3 = _
      rw [hc s]
      show Knot.SphereTube.tubeFun 0 (t₀, w) 3 = _
      simp [Knot.SphereTube.tubeFun_apply_three, Knot.SphereTube.twist]
    have hr : Real.sqrt ((c s).ambient 2 ^ 2 + (c s).ambient 3 ^ 2) =
        (Knot.SphereTube.rho (t₀, w))⁻¹ := by
      rw [e2, e3, mul_pow, mul_pow, ← mul_add, hw1, mul_one, Real.sqrt_sq hp.le]
    refine Circle.ext (Complex.ext ?_ ?_)
    · show (c s).ambient 2 / _ = _
      rw [hr, e2, mul_div_cancel_left₀ _ hp.ne', Circle.coe_exp]
    · show -(SolidTorus.side 1 * (c s).ambient 3) / _ = _
      rw [hr, show -(SolidTorus.side 1 * (c s).ambient 3) = (c s).ambient 3 by
        simp [SolidTorus.side], e3, mul_div_cancel_left₀ _ hp.ne', Circle.coe_exp]
  have h := hθ s
  change (SolidTorus.longitude (c s) : ℂ) = _ at h
  rw [hl, ← Circle.coe_exp, Circle.coe_inj, Circle.exp_eq_exp] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨-n, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_⟩
  push_cast
  linear_combination -hn

/-- Example. In the closure of the solid torus on the three-torus, whose auxiliary surface is an
annulus, the longitude is dual to the hemisphere capped off by a segment across the annulus. -/
theorem isSeifertCapping_hemisphere :
    SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val
      hemisphere SolidTorus.discDual := by
  refine ⟨Knot.SphereTube.tube 0, segment, ⟨SolidTorus.range_val_eq_exterior,
      Knot.SphereTube.preservesOrientation_tube 0⟩,
    ⟨⟨isKnotExterior_solidTorus, ?_⟩, meetsTubeInRadii_hemisphere.1⟩,
    ⟨isEmbedding_segment, fun s => ?_, (0 : Fin 2), (1 : Fin 2),
      (show (0 : Fin 2) ≠ 1 by decide), ?_, ?_⟩,
    ⟨SolidTorus.contMDiff_discDual, fun _ => Circle.norm_coe _, fun y => ?_,
      fun y _ => SolidTorus.discDual_regular y⟩, ?_⟩
  · rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere,
      show hemisphere = Knot.OpenBook.page 1 from Surgery.Unknot.hemisphereDisc_eq_page_one]
    exact Knot.OpenBook.isSeifertSurface_page 1
  · show ((1 : Circle), s) ∈ TopManifold.boundary 2 (Circle × unitInterval) ↔ _
    rw [TopManifold.boundary_circle_prod_unitInterval]
    exact Iff.rfl
  · exact ⟨(1 : Circle), Prod.ext inv_one rfl⟩
  · exact ⟨(1 : Circle), Prod.ext rfl rfl⟩
  · constructor
    · intro hy
      obtain ⟨x, rfl⟩ | ⟨⟨t, q⟩, rfl⟩ :=
        (show y ∈ range SolidTorus.inclM ∪ range SolidTorus.inclT by
          rw [SolidTorus.cover_univ]; trivial)
      · refine Or.inl ⟨x, ?_, rfl⟩
        have e : SolidTorus.longitude x = 1 := Circle.ext (by
          simpa [SolidTorus.discDual, SolidTorus.inclM] using hy)
        exact (longitude_eq_one_iff x).1 e
      · refine Or.inr ⟨(t, q), ⟨q.2, Prod.ext ?_ rfl⟩, rfl⟩
        show (1 : Circle) = q.1
        exact Circle.ext (by
          simpa [SolidTorus.discDual, SolidTorus.inclT, eq_comm] using hy)
    · rintro (⟨x, hx, rfl⟩ | ⟨⟨t, q⟩, ⟨s, hs⟩, rfl⟩)
      · show ((SolidTorus.coord3 (SolidTorus.inclM x)).2.2 : ℂ) = 1
        simp [SolidTorus.inclM, (longitude_eq_one_iff x).2 hx]
      · show ((SolidTorus.coord3 (SolidTorus.inclT (t, q))).2.2 : ℂ) = 1
        have e : q.1 = 1 := (congrArg Prod.fst hs).symm
        simp [SolidTorus.inclT, e]
  · have e : (fun x => SolidTorus.discDual (SolidTorus.closure.inclM x)) =
        fun x => (SolidTorus.direction 1 x : ℂ) := funext fun x => by
      show ((SolidTorus.coord3 (SolidTorus.inclM x)).2.2 : ℂ) = _
      simp [SolidTorus.inclM, SolidTorus.longitude]
    rw [e]
    exact turnsPositively_longitude

/-- Example. Let `θ` be a map to the circle of the complement of a knot of a closed oriented
3-manifold, with a Seifert surface as regular fibre, that is near the knot a function of the angle.
Its extension over the closure of the exterior by an annulus is dual to the surface capped off. -/
theorem isSeifertCapping_annulusClosure {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {oZ : Manifold.Orientation (𝓡 3) Z}
    (hT : T.PreservesOrientation oZ) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {F : Set Z} {δ : ℝ} {θ : Z → ℂ} (hF : Knot.IsSeifertSurface K F) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ) (hθn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
    (hθF : ∀ y ∉ K.carrier, θ y = 1 ↔ y ∈ F)
    (hθd : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
    (hθT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = collapse δ (w / ‖w‖)) :
    (annulusClosure hT hY).IsSeifertCapping K KnotExterior.Shell.val F
      (cappedFun T θ (collapse δ)) oZ :=
  isSeifertCapping_cappedFun hT hY hF hδ hδ1 hθ hθn hθF hθd hθT

/-- Example. Every knot of the 3-sphere has a Seifert surface that is capped off to a closed surface
in a closure of its exterior, with one handle more. -/
theorem exists_isSeifertCapping (K : Knot.Link (𝓡 3) S3 1) :
    ∃ (T : Knot.Tube K) (γ : SuturedManifold (shellOrientation T (Manifold.sphereOrientation 3)))
      (oY : Manifold.Orientation (𝓡 3) (Closed T)) (C : γ.Closure oY) (F : Set S3)
      (θ : Closed T → ℂ) (g : ℕ), γ.IsKnotExterior K KnotExterior.Shell.val ∧
        C.IsSeifertCapping K KnotExterior.Shell.val F θ ∧ Surface.IsOfType F g 1 0 ∧
          Surface.IsOfType {p | θ p = 1} (g + 1) 0 0 := by
  obtain ⟨T, F, δ, θ, h⟩ := exists_isSeifertMap K
  obtain ⟨g, hg⟩ := h.isSeifertSurface.1
  exact ⟨T, _, _, (seifertClosure h).closure, F, _, g, (seifertClosure h).isKnotExterior,
    (seifertClosure h).isSeifertCapping, hg, h.isOfType_cappedDual hg⟩

/-- Property. Every capped Seifert surface is closed, with one handle more than the Seifert
surface. -/
theorem isSeifertCapping_genus {Z Y : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z}
    {C : γ.Closure oY} {θ : Y → ℂ} (h : C.IsSeifertCapping K j F θ oZ) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) : Surface.IsOfType {y | θ y = 1} (g + 1) 0 0 :=
  isOfType_of_isSeifertCapping h hg

/-- Property. The surface that is capped off is connected: it is not a Seifert surface together with
a closed surface beside the knot. -/
theorem isConnected_of_isSeifertCapping {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {oZ : Manifold.Orientation (𝓡 3) Z}
    (hT : T.PreservesOrientation oZ) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {F : Set Z} {θ : Closed T → ℂ}
    (h : (annulusClosure hT hY).IsSeifertCapping K KnotExterior.Shell.val F θ oZ) :
    IsConnected F := by
  obtain ⟨_, _, -, ⟨⟨-, ⟨_, hF⟩, -⟩, -⟩, -⟩ := h
  exact isConnected_iff_connectedSpace.2 (Surface.IsOfType.connectedSpace hF)

/-- Property. The class depends on the surface alone: two duals of one capped Seifert surface are
homotopic. -/
theorem isSeifertCapping_unique {Z Y : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z}
    {C : γ.Closure oY} {θ η : Y → ℂ} (h : C.IsSeifertCapping K j F θ oZ)
    (h' : C.IsSeifertCapping K j F η oZ) (he : ∀ y, θ y = 1 ↔ η y = 1) :
    ∃ f : Y → ℝ, Continuous f ∧ ∀ y, η y = θ y * Complex.exp (f y * Complex.I) := by
  obtain ⟨f, hf, e⟩ := sameClassOn_of_isSeifertCapping h h' he
  exact ⟨f, continuousOn_univ.1 hf, fun y => e y trivial⟩

/-- The two poles of the circle `x₀ = x₁ = 0` on the axis `x₂`. -/
theorem exists_pole (u : ℝ) (hu : u ^ 2 = 1) :
    ∃ x : SolidTorus, SolidTorus.slice x = 0 ∧ x.ambient 2 = u ∧ x.ambient 3 = 0 := by
  have hv : (!₂[0, 0, u, 0] : EuclideanSpace ℝ (Fin 4)) ∈ sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [hu]
  refine ⟨SolidTorus.mk ⟨_, hv⟩ ?_, ?_, rfl, rfl⟩
  · show 0 ≤ 1 / 2 - SolidTorus.radial _
    simp [SolidTorus.radial]
  · ext k
    fin_cases k <;> simp [SolidTorus.slice, SolidTorus.ambient]

/-- Non-example. Along the map followed by a reflection, which is not the map of an exterior, no
function is dual to a capped surface. -/
theorem not_isSeifertCapping_reflect (F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (θ : SolidTorus.Torus3 → ℂ) :
    ¬ SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle
      (Braid.reflectDiffeomorph ∘ SolidTorus.val) F θ :=
  fun ⟨_, _, _, ⟨⟨h, _⟩, _⟩, _⟩ => not_isKnotExterior_reflect h

/-- Non-example. A map of the exterior with a jump is the map of no exterior, so that along it no
function is dual to a capped surface. -/
theorem not_isSeifertCapping_of_not_continuous {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {oZ : Manifold.Orientation (𝓡 3) Z}
    (hT : T.PreservesOrientation oZ) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oZ.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {j : KnotExterior.Shell T → Z} (hj : ¬ Continuous j) (F : Set Z) (θ : Closed T → ℂ) :
    ¬ (annulusClosure hT hY).IsSeifertCapping K j F θ oZ :=
  fun h => hj (isKnotExterior_of_isSeifertCapping h).choose_spec.1.continuous

/-- Non-example. The dual of the surface of the closure is dual to no capped hemisphere. -/
theorem not_isSeifertCapping_dual :
    ¬ SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val hemisphere
      SolidTorus.closure.dual := by
  rintro ⟨T, a, -, -, -, ⟨-, -, hfib, -⟩, -⟩
  obtain ⟨x, hx, h2, h3⟩ := exists_pole 1 (one_pow 2)
  have h := (hfib (SolidTorus.closure.inclM x)).2
    (Or.inl ⟨x, ⟨h3, h2.symm ▸ zero_le_one⟩, rfl⟩)
  have h0 : SolidTorus.height x = 0 := by
    simp [SolidTorus.height, hx, Test.drumHeight]
  revert h
  show Test.ballDual (SolidTorus.inclM x) ≠ 1
  simp [Test.ballDual, SolidTorus.inclM, SolidTorus.mk3, h0]
  norm_num

/-- Non-example. The longitude is not dual to the opposite hemisphere capped off. -/
theorem not_isSeifertCapping_opposite :
    ¬ SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val
      {x : S3 | x.1 3 = 0 ∧ x.1 2 ≤ 0} SolidTorus.discDual := by
  rintro ⟨T, a, -, -, -, ⟨-, -, hfib, -⟩, -⟩
  obtain ⟨x, -, h2, h3⟩ := exists_pole (-1) (by norm_num)
  have h := (hfib (SolidTorus.closure.inclM x)).2
    (Or.inl ⟨x, ⟨h3, h2.symm ▸ by norm_num⟩, rfl⟩)
  have e : SolidTorus.longitude x = 1 := Circle.ext (by
    simpa [SolidTorus.discDual, SolidTorus.closure, SolidTorus.inclM] using h)
  have h2' : (0 : ℝ) ≤ x.ambient 2 := ((longitude_eq_one_iff x).1 e).2
  linarith

/-- Non-example. The square of the longitude is not dual to the capped hemisphere: its fibre
has a second sheet. -/
theorem not_isSeifertCapping_sq :
    ¬ SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val hemisphere
      fun y => SolidTorus.discDual y ^ 2 := by
  rintro ⟨T, a, -, -, -, ⟨-, -, hfib, -⟩, -⟩
  obtain ⟨x, hs, h2, h3⟩ := exists_pole (-1) (by norm_num)
  have hl : (SolidTorus.longitude x : ℂ) = -1 := by
    refine Complex.ext ?_ ?_
    · show x.ambient 2 / _ = _
      simp [h2, h3]
    · show -(SolidTorus.side 1 * x.ambient 3) / _ = _
      simp [h3]
  have h0 : SolidTorus.height x = 0 := by
    simp [SolidTorus.height, hs, Test.drumHeight]
  have hw : SolidTorus.width x = 0 := by
    have := congrArg (fun v : Test.Space => v 0) hs
    simp [SolidTorus.slice] at this
    simp [SolidTorus.width, this]
  have hθ : SolidTorus.discDual (SolidTorus.closure.inclM x) ^ 2 = 1 := by
    show ((SolidTorus.coord3 (SolidTorus.inclM x)).2.2 : ℂ) ^ 2 = 1
    simp [SolidTorus.inclM, hl]
  rcases (hfib _).1 hθ with ⟨x', hx', he⟩ | ⟨⟨t, q⟩, -, he⟩
  · have he' := congrArg (fun y => (SolidTorus.coord3 y).2.2) he
    simp [SolidTorus.closure, SolidTorus.inclM] at he'
    have := congrArg (fun z : Circle => (z : ℂ).re) he'
    rw [(longitude_eq_one_iff x').2 hx'] at this
    simp [hl] at this
    linarith
  · change SolidTorus.inclT (t, q) = SolidTorus.inclM x at he
    have hh : ∀ s : ℝ, s ^ 2 = 1 → (t : ℝ) ≠ s → False := fun s hs1 ht => by
      obtain ⟨i, z, -, e⟩ := SolidTorus.meet_annulus hs1
        (x := x) (by rw [h0]; rintro rfl; norm_num at hs1) ht he.symm
      have := (SolidTorus.coords_collar i z (abs_le.2 t.2)).2
      rw [← e, hw] at this
      exact SolidTorus.side_ne_zero i this.symm
    by_cases ht : (t : ℝ) = 1
    · exact hh (-1) (by norm_num) (by rw [ht]; norm_num)
    · exact hh 1 (one_pow 2) ht

/-- Non-example. The conjugate of the longitude has the capped hemisphere as regular fibre, but
turns negatively around the meridians: its class is the negative one. -/
theorem not_isSeifertCapping_conj :
    ¬ SolidTorus.closure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val hemisphere
      fun y => (starRingEnd ℂ) (SolidTorus.discDual y) := by
  rintro ⟨T, a, ⟨hr, hT⟩, -, -, -, hw⟩
  obtain ⟨c, φ, hφ, hc, hl, h1⟩ := SolidTorus.exists_meridian_lift T hr hT
  have h := hw 0 c (fun s => -φ s) hφ.neg hc (fun s => by
    show (starRingEnd ℂ) ((SolidTorus.coord3 (SolidTorus.inclM (c s))).2.2 : ℂ) = _
    simp only [SolidTorus.inclM, SolidTorus.coord3_mk3, SolidTorus.longitude]
    rw [hl s, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp, mul_neg]) 0
  simp only [zero_add, h1] at h
  linarith

/-- Non-example. A dual of a capped surface that runs over `1` with speed zero has the same fibre,
but not as a regular one. -/
theorem not_isSeifertCapping_of_critical {Z Y : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] {γ : SuturedManifold o} {oZ : Manifold.Orientation (𝓡 3) Z}
    {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z}
    {C : γ.Closure oY} {θ : Y → ℂ} (h : C.IsSeifertCapping K j F θ oZ) :
    ¬ C.IsSeifertCapping K j F (fun y => θ y * Complex.exp (-((θ y).im : ℂ) * Complex.I)) oZ := by
  obtain ⟨T, a, -, -, -, ⟨hs, -, hfib, -⟩, -⟩ := h
  rintro ⟨-, -, -, -, -, ⟨-, -, -, hreg⟩, -⟩
  have h1 : θ (C.inclT (⟨0, by norm_num⟩, a 0)) = 1 := (hfib _).2 (Or.inr ⟨_, ⟨0, rfl⟩, rfl⟩)
  refine hreg (C.inclT (⟨0, by norm_num⟩, a 0)) (by simp [h1]) ?_
  have hu : HasFDerivAt (fun u : ℂ => u * Complex.exp (-(u.im : ℂ) * Complex.I))
      (Complex.ofRealCLM ∘L Complex.reCLM) 1 := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (1 : ℂ)).mul
      ((Complex.ofRealCLM ∘L Complex.imCLM).hasFDerivAt.neg.mul_const Complex.I).cexp).congr_fderiv
        ?_
    exact ContinuousLinearMap.ext fun w => Complex.ext (by simp) (by simp)
  rw [← h1] at hu
  have hθ := hu.hasMFDerivAt.comp _ ((hs _).mdifferentiableAt (by simp)).hasMFDerivAt
  have key : ∀ a b : ℂ, a = 1 → b.im = 0 → (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) a * b).im = 0 := by
    rintro _ b rfl hb
    simp [hb]
  exact ContinuousAlternatingMap.ext fun v => key _ _ (by simp [h1])
    ((congrArg Complex.im (DFunLike.congr_fun hθ.mfderiv (v 0))).trans (Complex.ofReal_im _))

/-- Non-example. The conjugate of the longitude turns negatively around the meridians. -/
theorem not_turnsPositively_conj :
    ¬ SuturedManifold.TurnsPositively (Knot.SphereTube.tube 0) SolidTorus.val
      (fun x => (starRingEnd ℂ) (SolidTorus.direction 1 x : ℂ)) := by
  intro hw
  obtain ⟨c, φ, hφ, hc, hl, h1⟩ := SolidTorus.exists_meridian_lift (Knot.SphereTube.tube 0)
    SolidTorus.range_val_eq_exterior (Knot.SphereTube.preservesOrientation_tube 0)
  have h := hw 0 c (fun s => -φ s) hφ.neg hc (fun s => by
    simp only []
    rw [hl s, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp, mul_neg]) 0
  simp only [zero_add, h1] at h
  linarith

end

end Sutured.KnotExteriorSanity
