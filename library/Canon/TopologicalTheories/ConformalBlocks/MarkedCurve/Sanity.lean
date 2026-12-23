/-
Tests of pointed curves on marked surfaces, their smooth paths and their motions.
-/
import Canon.Bordism.MarkedSurfaceUnion
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.Manifold.HalfSpaceAffineChart
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.TimeRegularity
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SphereTwistPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.QuantisationTheory.ConformalBlocks.TwistPathMotion
import Canon.Lemmas.QuantisationTheory.MotionRegularity
import Canon.Lemmas.QuantisationTheory.TwistVelocity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Conformal
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Tests of pointed curves

The round sphere is a complex curve by its stereographic coordinates, and no complex structure of
the standard orientation has a conjugate one among its charts.  The sphere marked at its poles is
a pointed curve without further points by positive multiples of those coordinates, by no others;
without marked points it needs a further point, while the empty surface needs none.  A twist which
fixes the poles with their coordinates carries no curve to itself, holomorphy failing.  A further
point which moves with a coordinate which grows makes a smooth path whose motion by the zero field
has the expansion `-a b' + (a'/a) s`; the field `z ↦ c z` adds `c s`; a jump makes no smooth path
and a field with a spike no motion.  The field `z ↦ z⁻¹` is a motion with a pole, the field
`z ↦ conj z` is none, and neither is the zero field with zero expansion where the points or their
coordinates move.  A jump of the complex structure, a corner in time and a jump at the poles make
no smooth paths, and images of the sphere marked at its poles keep the coordinates there.  Along a
smooth path the points move continuously.  The twists about the polar axis make a smooth path along
which the complex structure changes.  Every curve has an image along a morphism, all its images
have the same points, and the images of an image are images along the composites.  Two spheres
without marked points need more than one further point, and a change of the coordinates to second
order gives a curve which is no image under the identity.  Smoothness in time means every order, for
the further points and for families of coordinates.
-/

noncomputable section

open BordismB Metric Module FarTopology.RoundSphere
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.MarkedCurveSanity

attribute [local instance] RoundSphere.fact_finrank

/-- **Example**: the Riemann sphere, as a complex structure of the round sphere. -/
def roundComplex : ComplexStructure (ClosedOrientedManifold.sphere 2) where
  chartedSpace := RoundSphere.chartedSpace
  isRiemannSurface := RoundSphere.riemannSurface
  contMDiffOn_chart := by rintro _ ⟨σ, rfl⟩; exact contMDiffOn_poleChart σ
  preservesAt_chart := by rintro _ ⟨σ, rfl⟩ x hx; exact preservesAt_poleChart σ hx

/-- The differential of a complex function on the sphere, with complex values. -/
def differential (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f p v

/-- The differential kills the zero vector. -/
theorem differential_zero (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : differential f p 0 = 0 :=
  (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f p).map_zero

/-- The differential depends on the germ alone. -/
theorem differential_congr {f g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : f =ᶠ[𝓝 p] g)
    (v : EuclideanSpace ℝ (Fin 2)) : differential f p v = differential g p v := by
  have := h.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ))
  exact DFunLike.congr_fun this v

/-- The pole with a given sign is the origin of its coordinate. -/
theorem poleInverse_pos : poleInverse pos 0 = (MarkedSurface.sphereNorth :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.ext (by ext i; fin_cases i <;>
    simp [poleInverse, polePoint, pos, MarkedSurface.sphereNorth])

/-- The south pole is the origin of the other coordinate. -/
theorem poleInverse_neg : poleInverse neg 0 = (MarkedSurface.sphereSouth :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.ext (by ext i; fin_cases i <;>
    simp [poleInverse, polePoint, neg, MarkedSurface.sphereSouth])

theorem mfderiv_poleVector (σ : Sign) :
    differential (poleChart σ) (poleInverse σ 0) (poleVector σ) = 1 :=
  mfderiv_poleChart_comp σ 0 1

/-- The sphere marked at its poles with the rays of the positive real axes of their coordinates. -/
def polesSurface : MarkedSurface :=
  MarkedSurface.twoPointSphere (poleVector_ne_zero pos) (poleVector_ne_zero neg)

open Classical in
/-- The sign of a pole. -/
def poleSign (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Sign :=
  if p = poleInverse pos 0 then pos else neg

theorem pole_eq (p : polesSurface.points) :
    poleInverse (poleSign p.1) 0 = p.1 := by
  unfold poleSign
  split_ifs with h
  · exact h.symm
  · rcases MarkedSurface.mem_spherePoles.1 p.2 with hp | hp
    · exact absurd (hp.trans poleInverse_pos.symm) h
    · exact poleInverse_neg.trans hp.symm

theorem ray_pole (p : polesSurface.points) :
    polesSurface.ray p = rayOfNeZero ℝ (poleVector (poleSign p.1)) (poleVector_ne_zero _) := by
  obtain ⟨p, hp⟩ := p
  rcases MarkedSurface.mem_spherePoles.1 hp with rfl | rfl
  · have h : poleSign (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier) =
        pos := if_pos poleInverse_pos.symm
    simp only [h]
    exact MarkedSurface.poleRay_north _ _ hp
  · have h : poleSign (MarkedSurface.sphereSouth : (ClosedOrientedManifold.sphere 2).carrier) =
        neg := if_neg fun h => MarkedSurface.sphereNorth_ne_sphereSouth
          (poleInverse_pos.symm.trans h.symm)
    simp only [h]
    exact MarkedSurface.poleRay_south _ _ hp

theorem mfderiv_scaledChart (σ : Sign) {a : ℂ} (ha : a ≠ 0) (r : ℝ) :
    differential (scaledChart σ ha) (poleInverse σ 0) (r • poleVector σ) = r * a := by
  have h : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ 0) :=
    ((contMDiffOn_poleChart σ).contMDiffAt ((poleChart σ).open_source.mem_nhds
      ((poleChart σ).map_target (Set.mem_univ 0)))).mdifferentiableAt (by simp)
  change differential (fun p => a * poleChart σ p) (poleInverse σ 0) (r • poleVector σ) = _
  have e := ((ContinuousLinearMap.mul ℝ ℂ a).hasMFDerivAt (x := poleChart σ (poleInverse σ 0))).comp
    (poleInverse σ 0) h.hasMFDerivAt
  refine (DFunLike.congr_fun e.mfderiv (r • poleVector σ)).trans ?_
  change a * differential (poleChart σ) (poleInverse σ 0) (r • poleVector σ) = _
  rw [show differential (poleChart σ) (poleInverse σ 0) (r • poleVector σ) =
    r • differential (poleChart σ) (poleInverse σ 0) (poleVector σ) from map_smul _ r _]
  rw [mfderiv_poleVector]
  simp [mul_comm]

theorem scaledChart_pole (p : polesSurface.points) {a : ℂ} (ha : a ≠ 0) :
    p.1 ∈ (scaledChart (poleSign p.1) ha).source ∧ a * poleCoordinate (poleSign p.1) p.1.1 = 0 := by
  have key : ∀ (σ : Sign) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), poleInverse σ 0 = x →
      x ∈ (poleChart σ).source ∧ a * poleCoordinate σ x = 0 := by
    rintro σ _ rfl
    exact ⟨(poleChart σ).map_target (Set.mem_univ 0), by simp [poleCoordinate_poleInverse]⟩
  exact key _ _ (pole_eq p)

/-- **Example**: the sphere marked at its poles, as a pointed curve without further points, with
the stereographic coordinates multiplied by a positive number. -/
def polesCurve (a : ℝ) (ha : 0 < a) : PointedCurve polesSurface 0 where
  complexStructure := roundComplex
  insertion := ⟨⟨⟨Sum.elim (fun p => p.1) Fin.elim0,
      Sum.elim_injective.2 ⟨Subtype.val_injective, fun k => k.elim0, fun _ k => k.elim0⟩⟩,
      Sum.elim (fun p => scaledChart (poleSign p.1) (Complex.ofReal_ne_zero.2 ha.ne'))
        Fin.elim0⟩, fun i => by
    rcases i with p | k
    · exact ⟨scaledChart_mem_maximalAtlas _ _, scaledChart_pole p _⟩
    · exact k.elim0⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inl ⟨MarkedSurface.sphereNorth,
    MarkedSurface.mem_spherePoles.2 (Or.inl rfl)⟩,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      preconnectedSpace_sphere x).symm ▸ Set.mem_univ _⟩
  coord_ray p v hv hr := by
    obtain ⟨r, hr0, rfl⟩ := ((ray_eq_iff (poleVector_ne_zero (poleSign p.1)) hv).1
      ((hr.trans (ray_pole p)).symm)).exists_pos_left (poleVector_ne_zero _) hv
    have key : ∀ x, poleInverse (poleSign p.1) 0 = x →
        differential (scaledChart (poleSign p.1) (Complex.ofReal_ne_zero.2 ha.ne')) x
          (r • poleVector (poleSign p.1)) = r * a := by
      rintro _ rfl
      exact mfderiv_scaledChart _ _ r
    change (differential (scaledChart (poleSign p.1) _) p.1 (r • poleVector (poleSign p.1))).im = 0
      ∧ 0 < (differential (scaledChart (poleSign p.1) _) p.1 (r • poleVector (poleSign p.1))).re
    rw [key _ (pole_eq p)]
    simp [mul_pos hr0 ha]

/-- The sphere without marked points. -/
def plainSphere : MarkedSurface :=
  MarkedSurface.markedSphere ∅ fun p => absurd p.2 (Finset.notMem_empty _)

instance : IsEmpty plainSphere.points := ⟨fun p => Finset.notMem_empty _ p.2⟩

/-- A sphere without marked points has no pointed curve without further points. -/
theorem isEmpty_pointedCurve_plainSphere : IsEmpty (PointedCurve plainSphere 0) :=
  ⟨fun c => (c.exists_point_mem (poleInverse pos 0)).elim fun i _ => isEmptyElim i⟩

theorem pointIndex_plainSphere (i : PointIndex plainSphere 1) : i = Sum.inr 0 := by
  rcases i with p | k
  · exact isEmptyElim p
  · rw [Subsingleton.elim k 0]

instance : Subsingleton (PointIndex plainSphere 1) :=
  ⟨fun i j => by rw [pointIndex_plainSphere i, pointIndex_plainSphere j]⟩

/-- **Example**: the sphere without marked points, with one further point, of coordinate `b`, and
the coordinate `a (z - b)` at it. -/
def plainCurve {a : ℂ} (ha : a ≠ 0) (b : ℂ) : PointedCurve plainSphere 1 where
  complexStructure := roundComplex
  insertion := ⟨⟨⟨fun _ => poleInverse pos b, Function.injective_of_subsingleton _⟩,
    fun _ => affineChart ha b⟩, fun _ => ⟨affineChart_mem_maximalAtlas ha b,
      (poleChart pos).map_target (Set.mem_univ b), by
        show affineChart ha b (poleInverse pos b) = 0
        rw [affineChart_apply, poleCoordinate_poleInverse, sub_self, mul_zero]⟩⟩
  point_inl p := isEmptyElim p
  exists_point_mem x := ⟨Sum.inr 0,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      preconnectedSpace_sphere x).symm ▸ Set.mem_univ _⟩
  coord_ray p := isEmptyElim p

/-- A constant family of charts of the sphere is a coordinate family of a path of curves which are
all the Riemann sphere. -/
theorem isCoordinateFamilyAt_poleChart {a b : ℝ → ℂ} (ha : ∀ t, a t ≠ 0) (t : ℝ) {σ : Sign}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∈ (poleChart σ).source) :
    PointedCurve.IsCoordinateFamilyAt (fun τ => plainCurve (ha τ) (b τ))
      (fun _ => poleChart σ) t x := by
  refine ⟨Set.univ ×ˢ (poleChart σ).source,
    (isOpen_univ.prod (poleChart σ).open_source).mem_nhds ⟨trivial, hx⟩,
    (contMDiffOn_poleChart σ).comp contMDiff_snd.contMDiffOn fun q hq => hq.2,
    fun τ y hy => ?_, ?_⟩
  · let := RoundSphere.chartedSpace
    have := RoundSphere.isManifold
    exact ((contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
      (poleChart_mem_maximalAtlas σ)).contMDiffAt
        ((poleChart σ).open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
  · obtain ⟨A, hA, -⟩ := preservesAt_poleChart σ hx
    exact (funext hA : ⇑A = _) ▸ A.bijective

theorem exists_mem_poleChart_source (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ σ, x ∈ (poleChart σ).source :=
  ⟨_, RoundSphere.chartedSpace.chart_mem_atlas x |>.choose_spec ▸
    RoundSphere.chartedSpace.mem_chart_source x⟩

/-- **Example**: a further point and its coordinate which move smoothly make a smooth path. -/
theorem isSmoothPath_plainCurve {a b : ℝ → ℂ} (hsa : ContDiff ℝ ∞ a) (hsb : ContDiff ℝ ∞ b)
    (ha : ∀ t, a t ≠ 0) : PointedCurve.IsSmoothPath fun τ => plainCurve (ha τ) (b τ) := by
  refine ⟨fun t x => ?_, fun t i => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_mem_poleChart_source x
    exact ⟨_, isCoordinateFamilyAt_poleChart ha t hσ⟩
  · refine ⟨Set.univ ×ˢ (poleChart pos).source,
      (isOpen_univ.prod (poleChart pos).open_source).mem_nhds
        ⟨trivial, (poleChart pos).map_target (Set.mem_univ (b t))⟩, fun q hq => hq.2, ?_⟩
    refine ContMDiffOn.congr ?_ fun q _ => affineChart_apply (ha q.1) (b q.1) q.2
    exact ((contDiff_mul (𝕜 := ℝ) (n := ∞) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
      ((hsa.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk_space
        (((contMDiffOn_poleChart pos).comp contMDiff_snd.contMDiffOn fun q hq => hq.2).sub
          (hsb.contMDiff.comp contMDiff_fst).contMDiffOn)))

/-- **Smooth of every order**: a further point and its coordinate make a smooth path exactly when
they are smooth functions of time, of every order. -/
theorem isSmoothPath_plainCurve_iff {a b : ℝ → ℂ} (ha : ∀ t, a t ≠ 0) :
    (PointedCurve.IsSmoothPath fun τ => plainCurve (ha τ) (b τ)) ↔
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b :=
  ⟨fun h => h.contDiff_of_coord_eq (Sum.inr 0) fun τ y _ => affineChart_apply (ha τ) (b τ) y,
    fun h => isSmoothPath_plainCurve h.1 h.2 ha⟩

/-- **Coordinate families are smooth of every order** in time: the multiples of a chart of the
sphere by a factor without zeros are one at all times exactly when the factor is. -/
theorem isCoordinateFamilyAt_mul_iff {a : ℝ → ℂ} (ha : ∀ t, a t ≠ 0) {σ : Sign}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ∈ (poleChart σ).source) :
    (∀ t, PointedCurve.IsCoordinateFamilyAt (fun _ => plainCurve (one_ne_zero (α := ℂ)) 0)
      (fun τ y => a τ * poleChart σ y) t x) ↔ ContDiff ℝ ∞ a :=
  ⟨fun h => contDiff_iff_contDiffAt.2 fun t => (h t).contDiffAt_of_eq_mul, fun h t =>
    (isCoordinateFamilyAt_poleChart (a := 1) (b := 0) (fun _ => one_ne_zero) t hx).smooth_mul h
      (ha t)⟩

/-- A coordinate which jumps makes no smooth path. -/
theorem not_isSmoothPath_jump :
    ¬ PointedCurve.IsSmoothPath fun τ : ℝ => plainCurve
      (a := if τ < 0 then 1 else 2) (by split_ifs <;> norm_num) 0 := by
  rintro ⟨-, h⟩
  obtain ⟨U, hU, -, hz⟩ := h 0 (Sum.inr 0)
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun e : ℂ => ((0 : ℝ), poleInverse pos e) :=
    continuous_const.prodMk (contMDiff_poleInverse pos).continuous
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hW.mem_nhds (show ((0 : ℝ), poleInverse pos 0) ∈ W from h0)))
  set e : ℂ := ((r / 2 : ℝ) : ℂ) with he
  have hmem : ((0 : ℝ), poleInverse pos e) ∈ W := hball (by
    rw [Metric.mem_ball, dist_zero_right, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith)
  have hg : ContinuousAt (fun τ : ℝ => (if τ < 0 then (1 : ℂ) else 2) * e) 0 := by
    have h1 : ContinuousAt (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (plainCurve (a := if q.1 < 0 then 1 else 2) (by split_ifs <;> norm_num) 0).coord
          (Sum.inr 0) q.2) ((0 : ℝ), poleInverse pos e) :=
      hz.continuousOn.continuousAt (Filter.mem_of_superset (hW.mem_nhds hmem) hWU)
    refine (h1.comp' (f := fun τ : ℝ => (τ, poleInverse pos e))
      (continuous_id.prodMk continuous_const).continuousAt).congr (Filter.Eventually.of_forall
        fun τ => ?_)
    refine (affineChart_apply _ 0 (poleInverse pos e)).trans ?_
    rw [poleCoordinate_poleInverse, sub_zero]
  have h1 : Filter.Tendsto (fun τ : ℝ => (if τ < 0 then (1 : ℂ) else 2) * e) (𝓝[<] 0)
      (𝓝 ((1 : ℂ) * e)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
    rw [if_pos hτ]
  have := tendsto_nhds_unique h1 (hg.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [lt_irrefl, if_false] at this
  exact (by norm_num : (1 : ℂ) ≠ 2) (mul_right_cancel₀ (by simp [he, hr.ne']) this)

/-- **The points move continuously** along a smooth path. -/
theorem continuous_point {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (i : PointIndex S m) : Continuous fun t => (c t).point i :=
  hc.continuous_point i

/-- The zero field. -/
def zeroField (y : plainSphere.surface.carrier) : TangentSpace (𝓡 2) y :=
  (0 : EuclideanSpace ℝ (Fin 2))

/-- The speed along the zero field is the derivative in time. -/
theorem flowSpeed_zeroField (z : ℝ → plainSphere.surface.carrier → ℂ) (t : ℝ)
    (p : plainSphere.surface.carrier) :
    PointedCurve.flowSpeed z t zeroField p = deriv (fun τ => z τ p) t := by
  have : differential (z t) p (zeroField p) = 0 := map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) p)
  change deriv (fun τ => z τ p) t + differential (z t) p (zeroField p) = _
  rw [this, add_zero]

/-- The speed of a moving affine coordinate along the zero field. -/
theorem flowSpeed_affineChart {a b : ℝ → ℂ} (ha : ∀ t, a t ≠ 0) {t : ℝ} {a' b' : ℂ}
    (hda : HasDerivAt a a' t) (hdb : HasDerivAt b b' t)
    (p : plainSphere.surface.carrier) :
    PointedCurve.flowSpeed (S := plainSphere) (fun τ => (plainCurve (ha τ) (b τ)).coord (Sum.inr 0))
      t zeroField p = a' * (poleCoordinate pos p.1 - b t) - a t * b' := by
  have h : HasDerivAt (fun τ => (plainCurve (ha τ) (b τ)).coord (Sum.inr 0) p)
      (a' * (poleCoordinate pos p.1 - b t) + a t * (0 - b')) t :=
    (hda.fun_mul ((hasDerivAt_const t _).fun_sub hdb)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => affineChart_apply (ha τ) (b τ) p)
  refine ((flowSpeed_zeroField _ t p).trans h.deriv).trans ?_
  ring

/-- The sum of the expansions of two monomials. -/
theorem isExpansionAtZero_single_add (c d : ℂ) (m n : ℤ) :
    LaurentSeries.IsExpansionAtZero (HahnSeries.single m c + HahnSeries.single n d)
      fun s => c * s ^ m + d * s ^ n := by
  refine Filter.Eventually.of_forall fun s => ?_
  simp only [HahnSeries.coeff_add, add_mul]
  refine HasSum.add ?_ ?_
  · convert hasSum_single (f := fun k : ℤ => (HahnSeries.single m c).coeff k * s ^ k) m ?_ using 1
    · simp
    · exact fun k hk => by rw [HahnSeries.coeff_single_of_ne hk, zero_mul]
  · convert hasSum_single (f := fun k : ℤ => (HahnSeries.single n d).coeff k * s ^ k) n ?_ using 1
    · simp
    · exact fun k hk => by rw [HahnSeries.coeff_single_of_ne hk, zero_mul]

/-- An expansion of equal functions. -/
theorem isExpansionAtZero_congr {c : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (hFG : ∀ s, F s = G s) : c.IsExpansionAtZero G := by
  rwa [← funext hFG]

/-- **The sign and size of a motion**: a further point moving with velocity `b'`, with the
coordinate scaled at the rate `a'`, is the motion by the zero field with the expansion
`-a b' + (a'/a) s`. -/
theorem isMotion_plainCurve {a b : ℝ → ℂ} (ha : ∀ t, a t ≠ 0) {t : ℝ} {a' b' : ℂ}
    (hda : HasDerivAt a a' t) (hdb : HasDerivAt b b' t) :
    PointedCurve.IsMotion (fun τ => plainCurve (ha τ) (b τ)) t zeroField
      fun _ => HahnSeries.single 0 (-(a t * b')) + HahnSeries.single 1 (a' / a t) := by
  refine ⟨fun x _ => ?_, fun i => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_mem_poleChart_source x
    refine ⟨_, isCoordinateFamilyAt_poleChart ha t hσ, Set.univ, Filter.univ_mem, fun y _ => ?_⟩
    have h0 : PointedCurve.flowSpeed (S := plainSphere) (fun _ => poleChart σ) t zeroField =
        fun _ => (0 : ℂ) := by
      funext y
      exact (flowSpeed_zeroField _ t y).trans (deriv_const t _)
    rw [h0]
    exact mdifferentiableAt_const
  · rw [pointIndex_plainSphere i]
    refine isExpansionAtZero_congr (isExpansionAtZero_single_add (-(a t * b')) (a' / a t) 0 1)
      fun s => ?_
    refine Eq.trans ?_ (flowSpeed_affineChart ha hda hdb ((affineChart (ha t) (b t)).symm s)).symm
    rw [affineChart_symm_apply, poleCoordinate_poleInverse]
    have := ha t
    field_simp
    ring

/-- The tangent vector at the point of coordinate `z` which the coordinate takes to `v`. -/
def pushVector (z v : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse pos) z v

/-- The field `z ↦ c z` of the sphere. -/
def linearField (c : ℂ) (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 2) :=
  open Classical in
  if y ∈ (poleChart pos).source then pushVector (poleCoordinate pos y) (c * poleCoordinate pos y)
  else 0

theorem differential_linearField (c : ℂ) {σ : Sign}
    {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hy : y ∈ (poleChart σ).source) :
    differential (poleChart σ) y (linearField c y) = (σ : ℝ) * c * poleCoordinate σ y := by
  rcases σ.2 with hσ | hσ
  · obtain rfl : σ = pos := Subtype.ext hσ
    obtain ⟨z, rfl⟩ : ∃ z, poleInverse pos z = y := ⟨_, poleInverse_poleCoordinate pos hy⟩
    rw [linearField, if_pos hy, poleCoordinate_poleInverse]
    refine (mfderiv_poleChart_comp pos z (c * z)).trans ?_
    simp [pos]; rfl
  · obtain rfl : σ = neg := Subtype.ext hσ
    by_cases hpos : y ∈ (poleChart pos).source
    · obtain ⟨z, rfl⟩ : ∃ z, poleInverse pos z = y := ⟨_, poleInverse_poleCoordinate pos hpos⟩
      have hne : pos ≠ neg := fun h => by
        have := congrArg Subtype.val h
        norm_num [pos, neg] at this
      obtain ⟨hz, hval⟩ := poleChart_change hne (z := z) ⟨Set.mem_univ _, hy⟩
      rw [linearField, if_pos hpos, poleCoordinate_poleInverse, hval]
      have heq : (poleChart neg) ∘ poleInverse pos =ᶠ[𝓝 z] fun w => w⁻¹ := by
        filter_upwards [((poleChart pos).symm ≫ₕ poleChart neg).open_source.mem_nhds
          (show z ∈ _ from ⟨Set.mem_univ _, hy⟩)] with w hw
        exact (poleChart_change hne hw).2
      refine (mfderiv_comp_apply z (((contMDiffOn_poleChart neg).contMDiffAt
        ((poleChart neg).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
        ((contMDiff_poleInverse pos).mdifferentiableAt (by simp)) (c * z)).symm.trans ?_
      rw [heq.mfderiv_eq, mfderiv_eq_fderiv,
        ((hasDerivAt_inv hz).complexToReal_fderiv).fderiv]
      change (-(z ^ 2)⁻¹) * (c * z) = _
      simp [neg]
      field_simp
    · obtain rfl : y = poleInverse neg 0 := by
        rw [← poleInverse_poleCoordinate neg hy]
        congr 1
        simp only [mem_poleChart_source, pos, ne_eq, not_not, one_mul] at hpos
        have hs := sum_sq y
        have h0 : y.1 0 = -1 := by linarith
        rw [h0] at hs
        have h1 : y.1 1 = 0 := by nlinarith
        have h2 : y.1 2 = 0 := by nlinarith
        simp [poleCoordinate, h1, h2]
      rw [linearField, if_neg hpos, poleCoordinate_poleInverse, mul_zero]
      exact map_zero _

/-- **The field moves too**: along the constant path the field `z ↦ c z` is a motion, with
expansion `c s` at the origin. -/
theorem isMotion_linearField (c : ℂ) (t : ℝ) :
    PointedCurve.IsMotion (fun _ : ℝ => plainCurve one_ne_zero 0) t (linearField c)
      fun _ => HahnSeries.single 0 0 + HahnSeries.single 1 c := by
  refine ⟨fun x _ => ?_, fun i => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_mem_poleChart_source x
    obtain ⟨U, hU, hz⟩ := isCoordinateFamilyAt_poleChart (a := fun _ => 1) (b := fun _ => 0)
      (fun _ => one_ne_zero) t hσ
    refine ⟨fun _ => poleChart σ, ⟨U, hU, hz⟩, (poleChart σ).source,
      (poleChart σ).open_source.mem_nhds hσ,
      fun y hy => ?_⟩
    let := RoundSphere.chartedSpace
    have := RoundSphere.isManifold
    have hsp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => ((σ : ℝ) : ℂ) * c * poleChart σ y) y :=
      MDifferentiableAt.mul mdifferentiableAt_const
        (((contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
          (poleChart_mem_maximalAtlas σ)
          ).contMDiffAt ((poleChart σ).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    refine hsp.congr_of_eventuallyEq ?_
    filter_upwards [(poleChart σ).open_source.mem_nhds hy] with w hw
    simp only [PointedCurve.flowSpeed, deriv_const]
    exact (zero_add _).trans (differential_linearField c hw)
  · rw [pointIndex_plainSphere i]
    refine isExpansionAtZero_congr (isExpansionAtZero_single_add 0 c 0 1) fun s => ?_
    have e : (1 : ℂ)⁻¹ * s + - -(0 : ℂ) = s := by simp
    have hf : ((affineChart (one_ne_zero (α := ℂ)) 0) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) = poleChart pos :=
      funext fun q => (affineChart_apply _ 0 q).trans (by simp)
    change _ = deriv (fun _ : ℝ => (affineChart (one_ne_zero (α := ℂ)) 0 :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0))) t +
      differential (affineChart (one_ne_zero (α := ℂ)) 0) (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0))
        (linearField c (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0)))
    rw [e, hf, deriv_const, zero_add, differential_linearField c (σ := pos)
      (y := poleInverse pos s) ((poleChart pos).map_target (Set.mem_univ _))]
    rw [poleCoordinate_poleInverse]
    simp [pos]

/-- A field which is not continuous is no motion. -/
theorem not_isMotion_spike (t : ℝ) (ℓ : PointIndex plainSphere 1 → LaurentSeries ℂ) :
    ¬ PointedCurve.IsMotion (fun _ : ℝ => plainCurve one_ne_zero 0) t
      (open Classical in Pi.single (M := fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        EuclideanSpace ℝ (Fin 2)) (poleInverse pos 1) (poleVector pos)) ℓ := by
  classical
  rintro ⟨h, -⟩
  have hne : poleInverse pos 1 ≠ poleInverse pos 0 := fun h => one_ne_zero (α := ℂ) (by
    rw [← poleCoordinate_poleInverse pos 1, h, poleCoordinate_poleInverse])
  obtain ⟨z, ⟨U, hU, hz, -, hbij⟩, W, hW, hhol⟩ :=
    h (poleInverse pos 1) (by rintro ⟨i, hi⟩; exact hne hi.symm)
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 hU
  set G : ℝ × ℂ → ℂ := fun q => z q.1 (poleInverse pos q.2) with hG
  set j : ℝ × ℂ → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun q => (q.1, poleInverse pos q.2) with hj
  have hjs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j :=
    (contDiff_fst.contMDiff).prodMk ((contMDiff_poleInverse pos).comp contDiff_snd.contMDiff)
  have hP : IsOpen (j ⁻¹' O) := hO.preimage hjs.continuous
  have hG' : ContDiffOn ℝ ∞ G (j ⁻¹' O) :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp hjs.contMDiffOn fun q hq => hOU hq)
  have hD : ContinuousAt (fun w : ℂ => fderiv ℝ G (t, w) (1, 0)) 1 := by
    have := (hG'.continuousOn_fderiv_of_isOpen hP (by simp)).continuousAt
      (hP.mem_nhds (show (t, (1 : ℂ)) ∈ j ⁻¹' O from hOmem))
    exact (this.comp' (f := fun w : ℂ => (t, w))
      (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
  have hderiv : ∀ᶠ w in 𝓝 (1 : ℂ),
      deriv (fun τ => z τ (poleInverse pos w)) t = fderiv ℝ G (t, w) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hP.mem_nhds (show (t, (1 : ℂ)) ∈ j ⁻¹' O from hOmem))] with w hw
    have hd := ((hG'.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hw)).hasFDerivAt
    exact (hd.comp_hasDerivAt t (f := fun τ : ℝ => (τ, w))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t w))).deriv
  set V := Pi.single (M := fun _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    EuclideanSpace ℝ (Fin 2)) (poleInverse pos 1) (poleVector pos) with hV
  have hspeed : ContinuousAt (fun w => PointedCurve.flowSpeed (S := plainSphere) z t V
      (poleInverse pos w)) 1 :=
    (ContinuousAt.comp' (hhol _ (mem_of_mem_nhds hW)).continuousAt
      (contMDiff_poleInverse pos).continuous.continuousAt :)
  have hoff : ∀ᶠ w in 𝓝[≠] (1 : ℂ),
      fderiv ℝ G (t, w) (1, 0) = PointedCurve.flowSpeed (S := plainSphere) z t V
        (poleInverse pos w) := by
    filter_upwards [self_mem_nhdsWithin, hderiv.filter_mono nhdsWithin_le_nhds] with w hw1 hw2
    have hne' : poleInverse pos w ≠ poleInverse pos 1 := fun h => hw1 (by
      rw [Set.mem_singleton_iff, ← poleCoordinate_poleInverse pos w, h,
        poleCoordinate_poleInverse])
    have h0 : differential (z t) (poleInverse pos w) (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      differential_zero _ _
    change _ = deriv (fun τ => z τ (poleInverse pos w)) t +
      differential (z t) (poleInverse pos w) (V (poleInverse pos w))
    rw [show V (poleInverse pos w) = (0 : EuclideanSpace ℝ (Fin 2)) from Pi.single_eq_of_ne hne' _,
      h0, hw2, add_zero]
  have heq := tendsto_nhds_unique
    ((hD.tendsto.mono_left nhdsWithin_le_nhds).congr' hoff)
    (hspeed.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [PointedCurve.flowSpeed, ← hderiv.self_of_nhds] at heq
  have hzero : differential (z t) (poleInverse pos 1) (V (poleInverse pos 1)) = 0 :=
    (left_eq_add.1 heq :)
  rw [show V (poleInverse pos 1) = poleVector pos from Pi.single_eq_same _ _] at hzero
  exact poleVector_ne_zero pos (hbij.1 (hzero.trans (differential_zero (z t) _).symm))

/-- Complex conjugation reverses the orientation of the plane. -/
theorem not_preservesAt_conj (w : ℂ) :
    ¬ planeOrientation.PreservesAt planeOrientation (fun z => (starRingEnd ℂ) z) w := by
  rintro ⟨A, hA, hAo⟩
  have hlin : ∀ v : ℂ, (A v : ℂ) = Complex.conjCLE v := fun v =>
    (hA v).trans (DFunLike.congr_fun
      ((Complex.conjCLE.toContinuousLinearMap.hasMFDerivAt (x := w)).mfderiv) v)
  simp only [planeOrientation, Manifold.Orientation.ofModel] at hAo
  have hmap : _root_.Orientation.map (Fin (finrank ℝ ℂ)) Complex.conjCLE.toLinearEquiv
      (_root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
        Complex.orientation) =
      _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
        Complex.orientation := by
    have : A = Complex.conjCLE.toLinearEquiv := LinearEquiv.ext hlin
    subst this
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  rw [_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)] at hmap
  have hdet : LinearMap.det (Complex.conjCLE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 :=
    Complex.det_conjAe
  linarith [hmap.trans_eq hdet]

/-- **The orientation counts**: no complex structure of the sphere has the conjugate of a
stereographic coordinate as a chart, not even near one point. -/
theorem not_conjugate_chart (C : ComplexStructure (ClosedOrientedManifold.sphere 2))
    {e : OpenPartialHomeomorph (ClosedOrientedManifold.sphere 2).carrier ℂ}
    (he : e ∈ C.chartedSpace.atlas) {σ : Sign}
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ e.source)
    (hp' : p ∈ (poleChart σ).source) :
    ¬ (e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) =ᶠ[𝓝 p]
      fun q => (starRingEnd ℂ) (poleCoordinate σ q) := by
  intro h
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) p :=
    ((contMDiffOn_poleChart σ).contMDiffAt
      ((poleChart σ).open_source.mem_nhds hp')).mdifferentiableAt (by simp)
  exact not_preservesAt_conj _ ((preservesAt_poleChart σ hp').of_comp_right
    ((C.preservesAt_chart e he p hp).congr_of_eventuallyEq h)
    (Complex.conjCLE.toContinuousLinearMap.mdifferentiableAt) hd)

/-- The stereographic coordinates are holomorphic and their conjugates are not. -/
theorem isHolomorphicOn_poleChart (σ : Sign) :
    roundComplex.IsHolomorphicOn (poleChart σ) (poleChart σ).source ∧
      ¬ roundComplex.IsHolomorphicOn (fun q => (starRingEnd ℂ) (poleCoordinate σ q.1))
        (poleChart σ).source := by
  let := RoundSphere.chartedSpace
  have := RoundSphere.isManifold
  have h : ∀ y ∈ (poleChart σ).source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart σ) y := fun y hy =>
    ((contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
      (poleChart_mem_maximalAtlas σ)
      ).contMDiffAt ((poleChart σ).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨h, fun hc => ?_⟩
  have hmem := (poleChart σ).map_target (Set.mem_univ (0 : ℂ))
  have h2 : DifferentiableAt ℂ (starRingEnd ℂ) (0 : ℂ) := by
    have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart σ).symm (0 : ℂ) :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
        (poleChart_mem_maximalAtlas σ)
        ).contMDiffAt ((poleChart σ).open_target.mem_nhds (Set.mem_univ 0))).mdifferentiableAt
        (by simp)
    refine (mdifferentiableAt_iff_differentiableAt.1
      ((hc _ hmem).comp (0 : ℂ) hinv)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => ?_)
    exact congrArg _ (poleCoordinate_poleInverse σ z).symm
  have hu := (h2.hasFDerivAt.restrictScalars ℝ).unique
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have h1 := DFunLike.congr_fun hu 1
  have hI := DFunLike.congr_fun hu Complex.I
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_one] at h1 hI
  rw [show Complex.I = Complex.I • (1 : ℂ) by simp, map_smul, h1, smul_eq_mul, mul_one] at hI
  have := congrArg Complex.im hI
  norm_num at this

/-- **The rays count**: at a marked pole a coordinate which is a multiple of the stereographic one
is a positive multiple. -/
theorem pos_of_coord_eq (c : PointedCurve polesSurface 0) (p : polesSurface.points) {a : ℂ}
    (ha : a ≠ 0) (h : c.coord (Sum.inl p) =ᶠ[𝓝 p.1] scaledChart (poleSign p.1) ha) :
    a.im = 0 ∧ 0 < a.re := by
  obtain ⟨him, hre⟩ := c.coord_ray p (poleVector (poleSign p.1)) (poleVector_ne_zero _)
    (ray_pole p).symm
  have key : ∀ x, poleInverse (poleSign p.1) 0 = x →
      differential (scaledChart (poleSign p.1) ha) x (poleVector (poleSign p.1)) = a := by
    rintro _ rfl
    simpa using mfderiv_scaledChart (poleSign p.1) ha 1
  have hd : differential (c.coord (Sum.inl p)) p.1 (poleVector (poleSign p.1)) = a :=
    (differential_congr h _).trans (key _ (pole_eq p))
  exact ⟨by rw [← hd]; exact him, by rw [← hd]; exact hre⟩

/-- **Holomorphy counts in images**: the full twist is the identity near both poles, and still it
does not carry the curve of the sphere to itself. -/
theorem not_isImage_sphereTwist {a : ℝ} (ha : 0 < a) :
    ¬ PointedCurve.IsImage (S := polesSurface) (S' := polesSurface)
      (MarkedSurface.sphereTwist (poleVector_ne_zero pos) (poleVector_ne_zero neg))
      (polesCurve a ha) (polesCurve a ha) := by
  rintro ⟨hφ, -⟩
  let := RoundSphere.chartedSpace
  have := RoundSphere.isManifold
  set T := MarkedSurface.sphereTwist (poleVector_ne_zero pos) (poleVector_ne_zero neg) with hT
  set φ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x => T.1 x with hφdef
  have hmem : ∀ z : ℂ, φ (poleInverse pos z) ∈ (poleChart pos).source := fun z => by
    rw [mem_poleChart_source]
    intro h
    change 1 + (1 : ℝ) * _ = 0 at h
    rw [one_mul] at h
    have hs := sum_sq (φ (poleInverse pos z))
    have h0 : (φ (poleInverse pos z)).1 0 = -1 := by linarith
    have hsouth : φ (poleInverse pos z) = (MarkedSurface.sphereSouth :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      rw [h0] at hs
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · simpa [MarkedSurface.sphereSouth] using h0
      · have : (φ (poleInverse pos z)).1 1 = 0 := by nlinarith
        simpa [MarkedSurface.sphereSouth] using this
      · have : (φ (poleInverse pos z)).1 2 = 0 := by nlinarith
        simpa [MarkedSurface.sphereSouth] using this
    have heq : poleInverse pos z = (MarkedSurface.sphereSouth :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      T.1.injective (hsouth.trans (MarkedSurface.sphereTwist_apply_south _ _).symm)
    have := (poleChart pos).map_target (Set.mem_univ z)
    rw [poleChart_symm_apply, heq] at this
    simp [pos, MarkedSurface.sphereSouth] at this
  set g : ℂ → ℂ := fun z => poleCoordinate pos (φ (poleInverse pos z)) with hg
  have hd : Differentiable ℂ g := fun z => by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart pos).symm z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
        (poleChart_mem_maximalAtlas pos)
        ).contMDiffAt ((poleChart pos).open_target.mem_nhds (Set.mem_univ z))).mdifferentiableAt
        (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart pos) (φ (poleInverse pos z)) :=
      ((contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
        (poleChart_mem_maximalAtlas pos)
        ).contMDiffAt ((poleChart pos).open_source.mem_nhds (hmem z))).mdifferentiableAt (by simp)
    have h3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := hφ
    exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp z ((h3 _).comp z h1))
  have hnear : g =ᶠ[𝓝 0] id := by
    have hN : (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier).1 0 = 1 :=
      MarkedSurface.sphereNorth_val_zero
    have := Manifold.sphereAxisTwist_eventuallyEq_id (x := poleInverse pos 0)
      (Surface.contDiff_twistAngle (1 / 2)) (by
        rw [show (poleInverse pos 0).1 0 = 1 by rw [poleInverse_pos]; exact hN]
        exact MarkedSurface.eventually_cos_twistAngle_one)
    filter_upwards [(contMDiff_poleInverse pos).continuous.continuousAt.preimage_mem_nhds this]
      with z hz
    exact (congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => poleCoordinate pos x.1)
      hz).trans (poleCoordinate_poleInverse pos z)
  have hgid : g = id := (hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (differentiable_id.differentiableOn.analyticOnNhd isOpen_univ) hnear
  have h1 : g 1 = -1 := by
    have h0 : (poleInverse pos 1).1 0 = 0 := by simp [poleInverse, polePoint]
    have hv : (φ (poleInverse pos 1)).1 = -(poleInverse pos 1).1 :=
      MarkedSurface.sphereTwist_val_of_zero _ _ h0
    simp only [hg, hv]
    simp [poleCoordinate, poleInverse, polePoint, pos]
    norm_num
  rw [hgid] at h1
  norm_num at h1

/-- A curve is its own image under the identity, and curves with coordinates of different size
are not images of each other. -/
theorem isImage_refl_iff {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    PointedCurve.IsImage ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl plainSphere⟩
      (plainCurve ha 0) (plainCurve ha' 0) ↔ a' = a := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1
      ((contMDiff_poleInverse pos).continuous.continuousAt.preimage_mem_nhds (x := (0 : ℂ))
        (show {y | (plainCurve ha' 0).coord (Sum.inr 0) y = (plainCurve ha 0).coord (Sum.inr 0) y} ∈
          𝓝 (poleInverse pos 0) from h.2.2.1 0))
    set e : ℂ := ((s / 2 : ℝ) : ℂ) with he
    have heq : affineChart ha' 0 (poleInverse pos e) = affineChart ha 0 (poleInverse pos e) :=
      hball (by rw [Metric.mem_ball, dist_zero_right, he, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hs)]; linarith)
    rw [affineChart_apply, affineChart_apply, poleCoordinate_poleInverse, sub_zero] at heq
    exact mul_right_cancel₀ (by simp [he, hs.ne']) heq
  · rintro rfl
    exact ⟨mdifferentiable_id, fun _ => rfl, fun _ => Filter.Eventually.of_forall fun _ => rfl,
      fun p => isEmptyElim p⟩

/-- Every curve has an image along a morphism, and the images of that along a second one are
images along the composite. -/
theorem exists_isImage_trans {S T U : MarkedSurface} {m : ℕ}
    (φ : MarkedSurface.Morphism.MarkedDiffeo S T) (ψ : MarkedSurface.Morphism.MarkedDiffeo T U)
    (c : PointedCurve S m) :
    ∃ c', PointedCurve.IsImage φ c c' ∧ ∀ c'', PointedCurve.IsImage ψ c' c'' →
      PointedCurve.IsImage (MarkedSurface.Morphism.MarkedDiffeo.trans φ ψ) c c'' :=
  ⟨c.image φ, c.isImage_image φ, fun _ h => (c.isImage_image φ).trans h⟩

/-- **Images of one curve have the same points**, the further ones too. -/
theorem point_eq_of_isImage {S S' : MarkedSurface} {m : ℕ}
    {φ : MarkedSurface.Morphism.MarkedDiffeo S S'} {c : PointedCurve S m}
    {c' c'' : PointedCurve S' m} (h' : PointedCurve.IsImage φ c c')
    (h'' : PointedCurve.IsImage φ c c'') : ∀ i, c'.point i = c''.point i
  | .inl p => (c'.point_inl p).trans (c''.point_inl p).symm
  | .inr k => (h'.2.1 k).trans (h''.2.1 k).symm

/-- **The speed under a change of coordinates**: a change `g` of the coordinate, holomorphic at
each time and smooth in time, takes the speed `v` to `∂ g / ∂ t + g' v`.  So the speed along a field
is holomorphic in all coordinate families near a point if it is in one. -/
theorem flowSpeed_change {S : MarkedSurface} (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y)
    {z : ℝ → S.surface.carrier → ℂ} {g : ℝ → ℂ → ℂ} {t : ℝ} {y : S.surface.carrier}
    (hz : DifferentiableAt ℝ (fun τ => z τ y) t) (hzt : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z t) y)
    (hg : DifferentiableAt ℝ (fun q : ℝ × ℂ => g q.1 q.2) (t, z t y))
    (hgt : DifferentiableAt ℂ (g t) (z t y)) :
    PointedCurve.flowSpeed (fun τ q => g τ (z τ q)) t V y =
      deriv (fun τ => g τ (z t y)) t + deriv (g t) (z t y) * PointedCurve.flowSpeed z t V y := by
  set L := fderiv ℝ (fun q : ℝ × ℂ => g q.1 q.2) (t, z t y) with hL
  have h1 : HasDerivAt (fun τ => g τ (z τ y)) (L (1, deriv (fun τ => z τ y) t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, z τ y))
      ((hasDerivAt_id' t).prodMk hz.hasDerivAt)
  have h2 : HasDerivAt (fun τ => g τ (z t y)) (L (1, 0)) t :=
    hg.hasFDerivAt.comp_hasDerivAt t (f := fun τ => (τ, z t y))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (z t y)))
  have h3 : HasFDerivAt (g t) (L.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) (z t y) :=
    hg.hasFDerivAt.comp (z t y) (hasFDerivAt_prodMk_right t (z t y))
  have h4 : ∀ v : ℂ, L (0, v) = deriv (g t) (z t y) * v := fun v =>
    (DFunLike.congr_fun (h3.unique hgt.hasDerivAt.complexToReal_fderiv) v).trans rfl
  let d : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) y (V y)
  let e : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun q => g t (z t q)) y (V y)
  have h5 : e = L (0, d) :=
    DFunLike.congr_fun ((h3.hasMFDerivAt.comp y hzt.hasMFDerivAt).mfderiv) (V y)
  change deriv (fun τ => g τ (z τ y)) t + e =
    deriv (fun τ => g τ (z t y)) t + deriv (g t) (z t y) * (deriv (fun τ => z τ y) t + d)
  rw [h1.deriv, h2.deriv, h5, mul_add, ← h4, ← h4, ← map_add, ← map_add, ← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- A function which is holomorphic for a complex structure on an open set is smooth there for the
surface. -/
theorem contMDiffOn_of_isHolomorphicOn {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    {f : S.carrier → ℂ} {U : Set S.carrier} (hU : IsOpen U) (hf : C.IsHolomorphicOn f U) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f U := by
  intro y hy
  let e : OpenPartialHomeomorph C.Curve ℂ := chartAt ℂ (show C.Curve from y)
  have hye : y ∈ e.source := mem_chart_source ℂ (show C.Curve from y)
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hU
  have hd : DifferentiableOn ℂ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := fun w hw =>
    (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w (hf _ hw.2)
      (((contMDiffOn_chart_symm (n := ω) (I := 𝓘(ℂ))).contMDiffAt
        (e.open_target.mem_nhds hw.1)).mdifferentiableAt (by simp)))).differentiableWithinAt
  have hg : ContDiffAt ℝ ∞ (f ∘ e.symm) (e y) :=
    ((hd.analyticOnNhd hV) (e y) ⟨e.map_source hye,
      show e.symm (e y) ∈ U by rw [e.left_inv hye]; exact hy⟩).contDiffAt.restrict_scalars ℝ
  have he : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (M := S.carrier) e y :=
    (C.contMDiffOn_chart e (chart_mem_atlas ℂ (show C.Curve from y))).contMDiffAt
      (e.open_source.mem_nhds hye)
  refine ((hg.contMDiffAt.comp y he).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [e.open_source.mem_nhds hye] with w hw
  exact (congrArg f (e.left_inv hw)).symm

/-- The coordinate at a marked point vanishes at that point. -/
theorem coord_marked_eq_zero {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) (p : S.points) :
    c.coord (Sum.inl p) p = 0 :=
  (congrArg (c.coord (Sum.inl p)) (c.point_inl p)).symm.trans (c.insertion.2 (Sum.inl p)).2.2

/-- **The expansion counts**: the zero field with zero expansion is no motion of a moving point. -/
theorem not_isMotion_zero_expansion (t : ℝ) :
    ¬ PointedCurve.IsMotion
      (fun τ : ℝ => plainCurve (one_ne_zero (α := ℂ)) (τ : ℂ)) t zeroField fun _ => 0 := by
  intro h
  obtain ⟨s, hs⟩ := (h.2 (Sum.inr 0)).exists
  have key := flowSpeed_affineChart (a := fun _ => (1 : ℂ)) (b := fun τ : ℝ => (τ : ℂ))
    (fun _ => one_ne_zero) (hasDerivAt_const t (1 : ℂ)) (Complex.ofRealCLM.hasDerivAt (x := t))
  simp only [HahnSeries.coeff_zero, zero_mul] at hs
  have h0 := hs.unique hasSum_zero
  rw [key] at h0
  norm_num at h0

/-- **Coordinates at marked points count in images**. -/
theorem isImage_poles_iff {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    PointedCurve.IsImage ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl polesSurface⟩
      (polesCurve a ha) (polesCurve a' ha') ↔ a' = a := by
  refine ⟨fun h => ?_, ?_⟩
  · have hN : (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier) ∈
        polesSurface.points := MarkedSurface.mem_spherePoles.2 (Or.inl rfl)
    have h1 := h.2.2.2 ⟨_, hN⟩
    have hd := differential_congr h1 (poleVector pos)
    have key : ∀ {b : ℝ} (hb : 0 < b) (σ : Sign), σ = pos →
        differential (scaledChart σ (Complex.ofReal_ne_zero.2 hb.ne')) MarkedSurface.sphereNorth
          (poleVector pos) = b := by
      rintro b hb _ rfl
      rw [← poleInverse_pos]
      simpa using mfderiv_scaledChart pos (Complex.ofReal_ne_zero.2 hb.ne') 1
    have hσ : poleSign (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier) =
        pos := if_pos poleInverse_pos.symm
    exact_mod_cast (key ha' _ hσ).symm.trans (hd.trans (key ha _ hσ))
  · rintro rfl
    exact ⟨mdifferentiable_id, fun k => k.elim0, fun k => k.elim0,
      fun p => Filter.Eventually.of_forall fun _ => rfl⟩

/-- The field `z ↦ z⁻¹`, meromorphic with its one pole at the origin. -/
def inverseField (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  open Classical in
  if y ∈ (poleChart pos).source then pushVector (poleCoordinate pos y) (poleCoordinate pos y)⁻¹
  else 0

/-- The speed of the field in the two coordinates: `1 / z` and `-u ^ 3`. -/
theorem differential_inverseField {σ : Sign} {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : y ∈ (poleChart σ).source) :
    differential (poleChart σ) y (inverseField y) =
      if σ = pos then (poleCoordinate σ y)⁻¹ else -poleCoordinate σ y ^ 3 := by
  rcases σ.2 with hσ | hσ
  · obtain rfl : σ = pos := Subtype.ext hσ
    obtain ⟨z, rfl⟩ : ∃ z, poleInverse pos z = y := ⟨_, poleInverse_poleCoordinate pos hy⟩
    rw [inverseField, if_pos hy, poleCoordinate_poleInverse, if_pos rfl]
    refine (mfderiv_poleChart_comp pos z z⁻¹).trans ?_
    simp [pos]; rfl
  · obtain rfl : σ = neg := Subtype.ext hσ
    have hne : pos ≠ neg := fun h => by
      have := congrArg Subtype.val h
      norm_num [pos, neg] at this
    rw [if_neg hne.symm]
    by_cases hpos : y ∈ (poleChart pos).source
    · obtain ⟨z, rfl⟩ : ∃ z, poleInverse pos z = y := ⟨_, poleInverse_poleCoordinate pos hpos⟩
      obtain ⟨hz, hval⟩ := poleChart_change hne (z := z) ⟨Set.mem_univ _, hy⟩
      rw [inverseField, if_pos hpos, poleCoordinate_poleInverse, hval]
      have heq : (poleChart neg) ∘ poleInverse pos =ᶠ[𝓝 z] fun w => w⁻¹ := by
        filter_upwards [((poleChart pos).symm ≫ₕ poleChart neg).open_source.mem_nhds
          (show z ∈ _ from ⟨Set.mem_univ _, hy⟩)] with w hw
        exact (poleChart_change hne hw).2
      refine (mfderiv_comp_apply z (((contMDiffOn_poleChart neg).contMDiffAt
        ((poleChart neg).open_source.mem_nhds hy)).mdifferentiableAt (by simp))
        ((contMDiff_poleInverse pos).mdifferentiableAt (by simp)) (z⁻¹ : ℂ)).symm.trans ?_
      rw [heq.mfderiv_eq, mfderiv_eq_fderiv,
        ((hasDerivAt_inv hz).complexToReal_fderiv).fderiv]
      change (-(z ^ 2)⁻¹) * z⁻¹ = _
      field_simp
    · obtain rfl : y = poleInverse neg 0 := by
        rw [← poleInverse_poleCoordinate neg hy]
        congr 1
        simp only [mem_poleChart_source, pos, ne_eq, not_not, one_mul] at hpos
        have hs := sum_sq y
        have h0 : y.1 0 = -1 := by linarith
        rw [h0] at hs
        have h1 : y.1 1 = 0 := by nlinarith
        have h2 : y.1 2 = 0 := by nlinarith
        simp [poleCoordinate, h1, h2]
      rw [inverseField, if_neg hpos, poleCoordinate_poleInverse]
      simp [differential_zero]

/-- **Motions have poles**: along the constant path `z ↦ z⁻¹` is a motion, with a simple pole. -/
theorem isMotion_inverseField (t : ℝ) :
    PointedCurve.IsMotion (fun _ : ℝ => plainCurve one_ne_zero 0) t inverseField
      fun _ => HahnSeries.single (-1) 1 + HahnSeries.single 0 0 := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_mem_poleChart_source x
    have hfam := isCoordinateFamilyAt_poleChart (a := fun _ => 1) (b := fun _ => 0)
      (fun _ => one_ne_zero) t hσ
    let := RoundSphere.chartedSpace
    have := RoundSphere.isManifold
    have hchart : ∀ y ∈ (poleChart σ).source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (poleChart σ) y :=
      fun y hy => ((contMDiffOn_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
          (poleChart_mem_maximalAtlas σ)
          ).contMDiffAt ((poleChart σ).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    set W := (poleChart σ).source \ {poleInverse pos 0}
    have hW : IsOpen W := (poleChart σ).open_source.sdiff isClosed_singleton
    have hxW : x ∈ W := ⟨hσ, fun h => hx ⟨Sum.inr 0, (Set.mem_singleton_iff.1 h).symm⟩⟩
    refine ⟨fun _ => poleChart σ, hfam, W, hW.mem_nhds hxW, fun y hy => ?_⟩
    have key : ∀ w ∈ W, PointedCurve.flowSpeed (S := plainSphere) (fun _ => poleChart σ) t
        inverseField w =
          if σ = pos then (poleChart σ w)⁻¹ else -(poleChart σ w * poleChart σ w * poleChart σ w) :=
      fun w hw => by
        simp only [PointedCurve.flowSpeed, deriv_const]
        refine (zero_add _).trans ((differential_inverseField hw.1).trans ?_)
        split_ifs
        · rfl
        · simp only [pow_succ, pow_zero, one_mul]; rfl
    suffices hsp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (fun w => if σ = pos then (poleChart σ w)⁻¹
        else -(poleChart σ w * poleChart σ w * poleChart σ w)) y from
      hsp.congr_of_eventuallyEq (Filter.eventually_of_mem (hW.mem_nhds hy) key)
    rcases σ.2 with hs | hs
    · obtain rfl : σ = pos := Subtype.ext hs
      simp only [if_pos]
      have h0 : poleChart pos y ≠ 0 := fun h => hy.2 (by
        refine Set.mem_singleton_iff.2 ?_
        rw [← poleInverse_poleCoordinate pos hy.1]
        exact congrArg _ h)
      exact MDifferentiableAt.comp (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (I' := 𝓘(ℂ)) y
        (differentiableAt_inv h0).mdifferentiableAt (hchart y hy.1)
    · have hne : σ ≠ pos := fun h => by
        have := congrArg Subtype.val h
        rw [hs] at this
        norm_num [pos] at this
      simp only [if_neg hne]
      exact (((hchart y hy.1).mul (hchart y hy.1)).mul (hchart y hy.1)).neg
  · rw [pointIndex_plainSphere i]
    refine isExpansionAtZero_congr (isExpansionAtZero_single_add 1 0 (-1) 0) fun s => ?_
    have e : (1 : ℂ)⁻¹ * s + - -(0 : ℂ) = s := by simp
    have hf : ((affineChart (one_ne_zero (α := ℂ)) 0) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) = poleChart pos :=
      funext fun q => (affineChart_apply _ 0 q).trans (by simp)
    change _ = deriv (fun _ : ℝ => (affineChart (one_ne_zero (α := ℂ)) 0 :
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ) (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0))) t +
      differential (affineChart (one_ne_zero (α := ℂ)) 0) (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0))
        (inverseField (poleInverse pos ((1 : ℂ)⁻¹ * s + - -0)))
    rw [e, hf, deriv_const, zero_add, differential_inverseField (σ := pos)
      (y := poleInverse pos s) ((poleChart pos).map_target (Set.mem_univ _))]
    rw [poleCoordinate_poleInverse, if_pos rfl]
    simp

/-- **The expansion counts at marked points**: the zero field with zero expansion is no motion of
coordinates which grow at the poles. -/
theorem not_isMotion_growingPoles (t : ℝ) :
    ¬ PointedCurve.IsMotion (fun τ => polesCurve (Real.exp τ) (Real.exp_pos τ)) t
      (fun _ : polesSurface.surface.carrier => (0 : EuclideanSpace ℝ (Fin 2))) fun _ => 0 := by
  intro h
  have hN : (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier) ∈
      polesSurface.points := MarkedSurface.mem_spherePoles.2 (Or.inl rfl)
  set σ := poleSign (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier)
  have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), HasSum (fun n : ℤ => (0 : LaurentSeries ℂ).coeff n * s ^ n) _ :=
    h.2 (Sum.inl ⟨_, hN⟩)
  obtain ⟨s, hs, hs0⟩ := (h2.and self_mem_nhdsWithin).exists
  simp only [HahnSeries.coeff_zero, zero_mul] at hs
  have h0 := hs.unique hasSum_zero
  have ha : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  set y := (scaledChart σ ha).symm s with hy
  have hval : (Real.exp t : ℂ) * poleCoordinate σ y = s :=
    (scaledChart σ ha).right_inv (Set.mem_univ _)
  have hd : HasDerivAt (fun τ : ℝ => (Real.exp τ : ℂ) * poleCoordinate σ y) s t :=
    hval ▸ ((Real.hasDerivAt_exp t).ofReal_comp.mul_const _)
  change deriv (fun τ : ℝ => (Real.exp τ : ℂ) * poleCoordinate σ y) t +
    differential (scaledChart σ ha) y 0 = 0 at h0
  rw [hd.deriv, differential_zero, add_zero] at h0
  exact hs0 h0

/-- The real differential of a complex differentiable slice commutes with `I`. -/
theorem fderiv_slice_I {G : ℝ × ℂ → ℂ} {q : ℝ × ℂ} (hG : DifferentiableAt ℝ G q)
    (h : DifferentiableAt ℂ (fun w => G (q.1, w)) q.2) :
    fderiv ℝ G q (0, Complex.I) = Complex.I * fderiv ℝ G q (0, 1) := by
  have h1 : HasFDerivAt (fun w => G (q.1, w))
      ((fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) q.2 :=
    hG.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  have e := h1.unique h.hasDerivAt.complexToReal_fderiv
  have eI : fderiv ℝ G q (0, Complex.I) = deriv (fun w => G (q.1, w)) q.2 * Complex.I :=
    DFunLike.congr_fun e Complex.I
  have e1 : fderiv ℝ G q (0, 1) = deriv (fun w => G (q.1, w)) q.2 * 1 := DFunLike.congr_fun e 1
  rw [eI, e1]
  ring

/-- A smooth family of holomorphic functions has a holomorphic derivative in time. -/
theorem differentiableAt_deriv_time {G : ℝ × ℂ → ℂ} {P : Set (ℝ × ℂ)} (hP : IsOpen P)
    (hG : ContDiffOn ℝ ∞ G P) (h : ∀ q ∈ P, DifferentiableAt ℂ (fun w => G (q.1, w)) q.2)
    {t : ℝ} {w : ℂ} (hw : (t, w) ∈ P) :
    DifferentiableAt ℂ (fun u => deriv (fun τ => G (τ, u)) t) w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (t, w) :=
    ((hG.fderiv_of_isOpen (m := ∞) hP le_rfl).differentiableOn (by simp)).differentiableAt
      (hP.mem_nhds hw)
  have hsymm := (hG.contDiffAt (hP.mem_nhds hw)).isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  have hF : HasFDerivAt (fun u => fderiv ℝ G (t, u) (1, 0))
      (((fderiv ℝ (fderiv ℝ G) (t, w)).flip (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) w :=
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℂ)) (t, w))).congr_fderiv
      (by simp)).comp w (hasFDerivAt_prodMk_right t w)
  have hv : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q (0, v))
      ((fderiv ℝ (fderiv ℝ G) (t, w)).flip (0, v)) (t, w) :=
    fun v => (hD.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), v) (t, w))).congr_fderiv
      (by simp)
  have heq := (hv Complex.I).unique (((hv 1).const_mul Complex.I).congr_of_eventuallyEq (by
    filter_upwards [hP.mem_nhds hw] with q hq
    exact fderiv_slice_I ((hG.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq))
      (h q hq)))
  have hdef := DFunLike.congr_fun heq (1, 0)
  refine (differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hF.differentiableAt, ?_⟩).congr_of_eventuallyEq ?_
  · rw [hF.fderiv]
    change fderiv ℝ (fderiv ℝ G) (t, w) (0, Complex.I) (1, 0) =
      Complex.I * fderiv ℝ (fderiv ℝ G) (t, w) (0, 1) (1, 0)
    rw [hsymm (0, Complex.I) (1, 0), hsymm (0, 1) (1, 0)]
    exact hdef
  · filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hP.mem_nhds hw)] with u hu
    exact (((hG.differentiableOn (by simp)).differentiableAt
      (hP.mem_nhds hu)).hasFDerivAt.comp_hasDerivAt t (f := fun τ : ℝ => (τ, u))
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t u))).deriv

/-- The inverses of the stereographic charts are holomorphic. -/
theorem mdifferentiableAt_poleInverse (σ : Sign) (w : ℂ) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := roundComplex.Curve) (poleInverse σ) w :=
  let := RoundSphere.chartedSpace
  have := RoundSphere.isManifold
  ((contMDiffOn_symm_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ))
    (poleChart_mem_maximalAtlas σ)
    ).contMDiffAt ((poleChart σ).open_target.mem_nhds (Set.mem_univ w))).mdifferentiableAt
    (by simp)

/-- A bump at the point of coordinate `1`, zero near the origin. -/
def nearOne : ContDiffBump (1 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The smooth field `z ↦ ψ z conj z`, zero near the poles and `conj z` near `1`. -/
def conjField (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 2) :=
  pushVector (poleCoordinate pos y)
    ((nearOne (poleCoordinate pos y) : ℂ) * (starRingEnd ℂ) (poleCoordinate pos y))

/-- **Holomorphy counts in motions**: the field `z ↦ conj z` is no motion of the constant path. -/
theorem not_isMotion_conjField (t : ℝ) (ℓ : PointIndex plainSphere 1 → LaurentSeries ℂ) :
    ¬ PointedCurve.IsMotion (fun _ : ℝ => plainCurve one_ne_zero 0) t conjField ℓ := by
  rintro ⟨h, -⟩
  have hne : poleInverse pos 1 ∉
      Set.range ((plainCurve (one_ne_zero (α := ℂ)) 0).point : PointIndex plainSphere 1 → _) := by
    rintro ⟨i, hi⟩
    exact one_ne_zero (α := ℂ) (by
      rw [← poleCoordinate_poleInverse pos 1, ← hi]; exact poleCoordinate_poleInverse pos 0)
  obtain ⟨z, ⟨U, hU, hz, hzh, hbij⟩, W, hW, hhol⟩ := h (poleInverse pos 1) hne
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 hU
  set G : ℝ × ℂ → ℂ := fun q => z q.1 (poleInverse pos q.2) with hG
  set j : ℝ × ℂ → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun q => (q.1, poleInverse pos q.2) with hj
  have hjs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j :=
    (contDiff_fst.contMDiff).prodMk ((contMDiff_poleInverse pos).comp contDiff_snd.contMDiff)
  have hP : IsOpen (j ⁻¹' O) := hO.preimage hjs.continuous
  have hG' : ContDiffOn ℝ ∞ G (j ⁻¹' O) :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp hjs.contMDiffOn fun q hq => hOU hq)
  have hslice : ∀ q ∈ j ⁻¹' O, DifferentiableAt ℂ (fun w => G (q.1, w)) q.2 := fun q hq =>
    mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := roundComplex.Curve) q.2 (hzh q.1 _ (hOU hq))
        (mdifferentiableAt_poleInverse pos q.2))
  have hmem : (t, (1 : ℂ)) ∈ j ⁻¹' O := hOmem
  have hA := differentiableAt_deriv_time hP hG' hslice hmem
  have hV : IsOpen {w : ℂ | (t, w) ∈ j ⁻¹' O} :=
    hP.preimage (continuous_const.prodMk continuous_id)
  have hB : DifferentiableAt ℂ (deriv fun w => G (t, w)) 1 :=
    (((DifferentiableOn.analyticOnNhd (fun w hw => (hslice (t, w) hw).differentiableWithinAt) hV)
      1 hmem).deriv).differentiableAt
  have hd : ∀ w : ℂ, (t, w) ∈ j ⁻¹' O → ∀ v : ℂ,
      differential (z t) (poleInverse pos w) (pushVector w v) =
        deriv (fun u => G (t, u)) w * v := fun w hw v => by
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z t) (poleInverse pos w) :=
      ((hz.contMDiffAt (Filter.mem_of_superset (hO.mem_nhds hw) hOU)).mdifferentiableAt
        (by simp)).comp (poleInverse pos w) (f := fun y : plainSphere.surface.carrier => (t, y))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    refine (mfderiv_comp_apply w h1
      ((contMDiff_poleInverse pos).mdifferentiableAt (by simp)) v).symm.trans ?_
    rw [mfderiv_eq_fderiv,
      show z t ∘ poleInverse pos = fun u => G (t, u) from rfl,
      (hslice (t, w) hw).hasDerivAt.complexToReal_fderiv.fderiv]
    rfl
  have hB1 : deriv (fun u => G (t, u)) 1 ≠ 0 := fun h0 => poleVector_ne_zero pos (by
    have e : pushVector 1 1 = 0 := hbij.1 (((hd 1 hmem 1).trans (by rw [h0, zero_mul])).trans
      (differential_zero (z t) _).symm)
    have := (mfderiv_poleChart_comp pos 1 1).symm.trans
      ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 1)) e).trans
        (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 1))))
    exact absurd this (one_ne_zero (α := ℂ)))
  have hS : DifferentiableAt ℂ (fun w => PointedCurve.flowSpeed (S := plainSphere) z t conjField
      (poleInverse pos w)) 1 :=
    mdifferentiableAt_iff_differentiableAt.1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := roundComplex.Curve) (1 : ℂ)
        (hhol _ (mem_of_mem_nhds hW)) (mdifferentiableAt_poleInverse pos 1))
  have hconj : DifferentiableAt ℂ (starRingEnd ℂ) (1 : ℂ) := by
    refine ((hS.fun_sub hA).fun_div hB hB1).congr_of_eventuallyEq ?_
    filter_upwards [nearOne.eventuallyEq_one, hV.mem_nhds hmem,
      hB.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hB1)] with w hw hwO hne'
    have e : PointedCurve.flowSpeed (S := plainSphere) z t conjField (poleInverse pos w) =
        deriv (fun τ => G (τ, w)) t + deriv (fun u => G (t, u)) w * (starRingEnd ℂ) w := by
      refine congrArg (deriv (fun τ => G (τ, w)) t + ·) ?_
      change differential (z t) (poleInverse pos w) (conjField (poleInverse pos w)) = _
      rw [conjField, poleCoordinate_poleInverse, hd w hwO, hw]
      simp
    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hne']
  have hu := (hconj.hasFDerivAt.restrictScalars ℝ).unique
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have h1 := DFunLike.congr_fun hu 1
  have hI := DFunLike.congr_fun hu Complex.I
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_one] at h1 hI
  rw [show Complex.I = Complex.I • (1 : ℂ) by simp, map_smul, h1, smul_eq_mul, mul_one] at hI
  have := congrArg Complex.im hI
  norm_num at this

/-- The full twist of the sphere. -/
def fullTwist : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier :=
  (MarkedSurface.sphereTwist (poleVector_ne_zero pos) (poleVector_ne_zero neg)).1

/-- The full twist is not holomorphic on the Riemann sphere. -/
theorem not_mdifferentiable_fullTwist : ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
    (M := roundComplex.Curve) (M' := roundComplex.Curve) fullTwist := fun h => by
  refine not_isImage_sphereTwist one_pos ⟨h, fun k => k.elim0, fun k => k.elim0, fun p => ?_⟩
  have hid : fullTwist =ᶠ[𝓝 p.1] id := by
    rcases MarkedSurface.mem_spherePoles.1 p.2 with hp | hp <;> rw [hp] <;>
      refine Manifold.sphereAxisTwist_eventuallyEq_id (Surface.contDiff_twistAngle _) ?_
    · rw [MarkedSurface.sphereNorth_val_zero]
      exact MarkedSurface.eventually_cos_twistAngle_one
    · rw [MarkedSurface.sphereSouth_val_zero]
      exact MarkedSurface.eventually_cos_twistAngle_neg_one
  have hp : fullTwist p.1 = p.1 := hid.eq_of_nhds
  filter_upwards [hid] with y hy
  change scaledChart (poleSign (fullTwist p.1)) _ (fullTwist y) = scaledChart (poleSign p.1) _ y
  simp only [hy, hp, id_eq]

/-- The inverse of the full twist, as a homeomorphism onto the Riemann sphere. -/
def untwist : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ roundComplex.Curve :=
  fullTwist.symm.toHomeomorph

/-- The Riemann sphere carried over by the full twist. -/
def twistedComplex : ComplexStructure (ClosedOrientedManifold.sphere 2) where
  chartedSpace := untwist.chartedSpacePullback
  isRiemannSurface :=
    letI := untwist.chartedSpacePullback (H := ℂ)
    { toIsManifold := untwist.isManifold_pullback 𝓘(ℂ) ω
      toT2Space := inferInstance }
  contMDiffOn_chart := by
    rintro _ ⟨e, he, rfl⟩
    exact (roundComplex.contMDiffOn_chart e he).comp fullTwist.symm.contMDiff.contMDiffOn
      fun y hy => hy.2
  preservesAt_chart := by
    rintro _ ⟨e, he, rfl⟩ y hy
    exact (roundComplex.preservesAt_chart e he _ hy.2).comp
      ((MarkedSurface.sphereTwist (poleVector_ne_zero pos)
        (poleVector_ne_zero neg)).2.1.diffeomorph_symm y)
      (((roundComplex.contMDiffOn_chart e he).contMDiffAt
        (e.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp))
      (fullTwist.symm.mdifferentiable (by simp) y)

theorem untwist_origin : untwist (poleInverse pos 0) = poleInverse pos 0 := by
  refine fullTwist.injective ((fullTwist.apply_symm_apply _).trans ?_)
  rw [poleInverse_pos]
  exact (MarkedSurface.sphereTwist_apply_north _ _).symm

/-- The sphere carried over by the twist, with the further point at the origin and the coordinate
`z` read through the twist. -/
def twistedPlainCurve : PointedCurve plainSphere 1 where
  complexStructure := twistedComplex
  insertion := ⟨⟨⟨fun _ => poleInverse pos 0, Function.injective_of_subsingleton _⟩,
    fun _ => untwist.toOpenPartialHomeomorph.trans (poleChart pos)⟩, fun _ =>
      ⟨by
        let := untwist.chartedSpacePullback (H := ℂ)
        have : IsManifold 𝓘(ℂ) ω (ClosedOrientedManifold.sphere 2).carrier :=
          untwist.isManifold_pullback 𝓘(ℂ) ω
        exact (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
          (show untwist.toOpenPartialHomeomorph.trans (poleChart pos) ∈
            atlas ℂ (ClosedOrientedManifold.sphere 2).carrier from
            ⟨poleChart pos, ⟨pos, rfl⟩, rfl⟩) :),
      ⟨Set.mem_univ _, by
        change untwist (poleInverse pos 0) ∈ (poleChart pos).source
        rw [untwist_origin]
        exact (poleChart pos).map_target (Set.mem_univ 0)⟩, by
        change poleChart pos (untwist (poleInverse pos 0)) = 0
        rw [untwist_origin]
        exact poleCoordinate_poleInverse pos 0⟩⟩
  point_inl p := isEmptyElim p
  exists_point_mem x := ⟨Sum.inr 0,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      preconnectedSpace_sphere x).symm ▸ Set.mem_univ _⟩
  coord_ray p := isEmptyElim p

/-- **The curves count in smooth paths**: a jump of the complex structure between two curves with
the same point and the same germ of the coordinate makes no smooth path. -/
theorem not_isSmoothPath_structureJump :
    ¬ PointedCurve.IsSmoothPath fun τ : ℝ =>
      if τ < 0 then twistedPlainCurve else plainCurve one_ne_zero 0 := by
  rintro ⟨h, -⟩
  refine not_mdifferentiable_fullTwist fun x => ?_
  obtain ⟨σ, hσ⟩ := exists_mem_poleChart_source x
  obtain ⟨σ', hσ'⟩ := exists_mem_poleChart_source (fullTwist x)
  set a := poleChart σ x with ha
  set b := poleChart σ' (fullTwist x) with hb
  have hxa : poleInverse σ a = x := (poleChart σ).left_inv hσ
  have hxb : poleInverse σ' b = fullTwist x := (poleChart σ').left_inv hσ'
  obtain ⟨z, U, hU, hz, hzh, hbij⟩ := h 0 (fullTwist x)
  obtain ⟨O, hOU, hO, hOmem⟩ := mem_nhds_iff.1 hU
  set j : ℝ × ℂ → ℝ × (ClosedOrientedManifold.sphere 2).carrier :=
    fun q => (q.1, fullTwist (poleInverse σ q.2)) with hj
  have hjs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j :=
    (contDiff_fst.contMDiff).prodMk (fullTwist.contMDiff.comp
      ((contMDiff_poleInverse σ).comp contDiff_snd.contMDiff))
  have hP : IsOpen (j ⁻¹' O) := hO.preimage hjs.continuous
  have hH : ContDiffOn ℝ ∞ (fun q => z q.1 (fullTwist (poleInverse σ q.2))) (j ⁻¹' O) :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp hjs.contMDiffOn fun q hq => hOU hq)
  set H : ℝ × ℂ → ℂ := fun q => z q.1 (fullTwist (poleInverse σ q.2)) with hHdef
  have hmem : ((0 : ℝ), a) ∈ j ⁻¹' O := by
    change ((0 : ℝ), fullTwist (poleInverse σ a)) ∈ O
    rw [hxa]
    exact hOmem
  have hHd : ∀ q ∈ j ⁻¹' O, DifferentiableAt ℝ H q := fun q hq =>
    (hH.differentiableOn (by simp)).differentiableAt (hP.mem_nhds hq)
  have hneg : ∀ q ∈ j ⁻¹' O, q.1 < 0 →
      fderiv ℝ H q (0, Complex.I) = Complex.I * fderiv ℝ H q (0, 1) := fun q hq hq0 => by
    have h0 := hzh q.1
    simp only [if_pos hq0] at h0
    have h1 := h0 _ (hOU hq)
    refine fderiv_slice_I (hHd q hq) (mdifferentiableAt_iff_differentiableAt.1 ?_)
    let := untwist.chartedSpacePullback (H := ℂ)
    exact MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := twistedComplex.Curve) q.2 h1
      (MDifferentiableAt.comp (I' := 𝓘(ℂ)) (M' := roundComplex.Curve) q.2
        ((untwist.contMDiff_pullback_symm 𝓘(ℂ) (n := ω)).mdifferentiableAt (by simp))
        (mdifferentiableAt_poleInverse σ q.2))
  have hI0 : fderiv ℝ H (0, a) (0, Complex.I) = Complex.I * fderiv ℝ H (0, a) (0, 1) := by
    have hc : ∀ v : ℂ, Filter.Tendsto (fun τ : ℝ => fderiv ℝ H (τ, a) (0, v)) (𝓝[<] 0)
        (𝓝 (fderiv ℝ H (0, a) (0, v))) := fun v => by
      have := ((hH.continuousOn_fderiv_of_isOpen hP (by simp)).continuousAt
        (hP.mem_nhds hmem)).clm_apply (continuousAt_const (y := ((0 : ℝ), v)))
      exact ((this.comp' (f := fun τ : ℝ => (τ, a))
        (continuous_id.prodMk continuous_const).continuousAt).tendsto).mono_left
          nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc Complex.I) (((hc 1).const_mul Complex.I).congr' ?_)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
          (hP.mem_nhds hmem))] with τ (hτ : τ < 0) hτO
    exact (hneg (τ, a) hτO hτ).symm
  have hgd : DifferentiableAt ℂ (fun w => z 0 (poleInverse σ' w)) b := by
    have h0 := hzh 0
    simp only [if_neg (lt_irrefl (0 : ℝ))] at h0
    have h1 := h0 (fullTwist x) (hOU hOmem)
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ))
      (M' := roundComplex.Curve) b ?_ (mdifferentiableAt_poleInverse σ' b))
    rw [hxb]
    exact h1
  have hz0 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (z 0) (fullTwist x) :=
    ((hz.contMDiffAt hU).mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hc0 : deriv (fun w => z 0 (poleInverse σ' w)) b ≠ 0 := fun h0 => by
    have hv : differential (z 0) (poleInverse σ' b)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ') b (1 : ℂ)) = 0 := by
      refine (mfderiv_comp_apply b (hxb.symm ▸ hz0)
        ((contMDiff_poleInverse σ').mdifferentiableAt (by simp)) (1 : ℂ)).symm.trans ?_
      have hf : HasFDerivAt (z 0 ∘ poleInverse σ') _ b := hgd.hasDerivAt.complexToReal_fderiv
      rw [mfderiv_eq_fderiv]
      refine (DFunLike.congr_fun hf.fderiv (1 : ℂ)).trans ?_
      rw [h0]
      simp
    have e : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleInverse σ') b (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) =
        0 := (hxb.symm ▸ hbij).1 (hv.trans (differential_zero _ _).symm)
    have := (mfderiv_poleChart_comp σ' b 1).symm.trans
      ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ') (poleInverse σ' b)) e).trans
        (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ') (poleInverse σ' b))))
    exact absurd this (one_ne_zero (α := ℂ))
  set S : ℂ → ℂ := fun w => poleChart σ' (fullTwist (poleInverse σ w)) with hS
  have hSa : S a = b := by simp only [hS, hb, hxa]
  have hSd : DifferentiableAt ℝ S a := by
    have h2 : fullTwist (poleInverse σ a) ∈ (poleChart σ').source := hxa.symm ▸ hσ'
    exact (contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_poleChart σ').contMDiffAt
      ((poleChart σ').open_source.mem_nhds h2)).comp a
        (fullTwist.contMDiff.comp (contMDiff_poleInverse σ)).contMDiffAt)).differentiableAt
          (by simp)
  have hnear : ∀ᶠ w in 𝓝 a, fullTwist (poleInverse σ w) ∈ (poleChart σ').source :=
    (fullTwist.contMDiff.comp (contMDiff_poleInverse σ)).continuous.continuousAt.preimage_mem_nhds
      ((poleChart σ').open_source.mem_nhds (show fullTwist (poleInverse σ a) ∈ _ from
        hxa.symm ▸ hσ'))
  have hcomp : HasFDerivAt (fun w => H (0, w))
      ((deriv (fun w => z 0 (poleInverse σ' w)) b • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ S a)) a := by
    refine ((hSa.symm ▸ hgd.hasDerivAt.complexToReal_fderiv :
      HasFDerivAt (fun w => z 0 (poleInverse σ' w)) _ (S a)).comp a
        hSd.hasFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with w hw
    exact congrArg (z 0) ((poleChart σ').left_inv hw).symm
  have e := hcomp.unique ((hHd _ hmem).hasFDerivAt.comp a (hasFDerivAt_prodMk_right 0 a))
  have eI : deriv (fun w => z 0 (poleInverse σ' w)) b * fderiv ℝ S a Complex.I =
      fderiv ℝ H (0, a) (0, Complex.I) := DFunLike.congr_fun e Complex.I
  have e1 : deriv (fun w => z 0 (poleInverse σ' w)) b * fderiv ℝ S a 1 =
      fderiv ℝ H (0, a) (0, 1) := DFunLike.congr_fun e 1
  have hSC : DifferentiableAt ℂ S a :=
    differentiableAt_complex_iff_differentiableAt_real.2 ⟨hSd, by
      refine mul_left_cancel₀ hc0 ?_
      rw [eI, hI0, ← e1, smul_eq_mul]
      ring⟩
  have hch : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := roundComplex.Curve) (poleChart σ) x :=
    (isHolomorphicOn_poleChart σ).1 x hσ
  refine ((mdifferentiableAt_poleInverse σ' (S a)).comp x
    (hSC.mdifferentiableAt.comp x hch)).congr_of_eventuallyEq ?_
  filter_upwards [(poleChart σ).open_source.mem_nhds hσ,
    fullTwist.continuous.continuousAt.preimage_mem_nhds
      ((poleChart σ').open_source.mem_nhds hσ')] with y hy hy'
  change fullTwist y = poleInverse σ' (poleChart σ' (fullTwist
    (poleInverse σ (poleChart σ y))))
  rw [show poleInverse σ (poleChart σ y) = y from (poleChart σ).left_inv hy]
  exact ((poleChart σ').left_inv (x := fullTwist y) hy').symm

/-- **A smooth path with a varying complex structure**: the images of the curve of the sphere
under the twists by `τ` times the full angle.  The one at `τ = 1` is not the curve itself. -/
theorem isSmoothPath_twisting :
    (PointedCurve.IsSmoothPath fun τ : ℝ =>
        (plainCurve (one_ne_zero (α := ℂ)) 0).image
          (SphereTwistPath.twist (fun p => absurd p.2 (Finset.notMem_empty _)) τ)) ∧
      ¬ PointedCurve.IsImage ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl plainSphere⟩
        (plainCurve (one_ne_zero (α := ℂ)) 0)
        ((plainCurve (one_ne_zero (α := ℂ)) 0).image
          (SphereTwistPath.twist (fun p => absurd p.2 (Finset.notMem_empty _)) 1)) := by
  refine ⟨SphereTwistPath.isSmoothPath_image _, fun h => not_mdifferentiable_fullTwist ?_⟩
  refine fun y => ((h.mdifferentiable_symm.comp (PointedCurve.isImage_image _ _).1) y
    ).congr_of_eventuallyEq (.of_forall fun z => ?_)
  exact Subtype.ext
    (SphereTwistPath.twist_one_apply (r := fun p => absurd p.2 (Finset.notMem_empty _)) z).symm

/-- A coordinate with a corner in time makes no smooth path. -/
theorem not_isSmoothPath_corner :
    ¬ PointedCurve.IsSmoothPath fun τ : ℝ => plainCurve
      (a := ((1 + |τ| : ℝ) : ℂ)) (Complex.ofReal_ne_zero.2 (by positivity)) 0 := by
  rintro ⟨-, h⟩
  obtain ⟨U, hU, -, hz⟩ := h 0 (Sum.inr 0)
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun e : ℂ => ((0 : ℝ), poleInverse pos e) :=
    continuous_const.prodMk (contMDiff_poleInverse pos).continuous
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hW.mem_nhds (show ((0 : ℝ), poleInverse pos 0) ∈ W from h0)))
  set e : ℂ := ((r / 2 : ℝ) : ℂ) with he
  have hmem : ((0 : ℝ), poleInverse pos e) ∈ W := hball (by
    rw [Metric.mem_ball, dist_zero_right, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith)
  have hg : ContDiffAt ℝ ∞ (fun τ : ℝ => ((1 + |τ| : ℝ) : ℂ) * e) 0 := by
    refine (contMDiffAt_iff_contDiffAt.1 ((hz.contMDiffAt
      (Filter.mem_of_superset (hW.mem_nhds hmem) hWU)).comp (0 : ℝ)
        (f := fun τ : ℝ =>
          ((τ, poleInverse pos e) : ℝ × plainSphere.surface.carrier))
        (contMDiff_id.prodMk contMDiff_const).contMDiffAt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => ?_)
    refine Eq.symm ((affineChart_apply _ 0 (poleInverse pos e)).trans ?_)
    rw [poleCoordinate_poleInverse, sub_zero]
  refine not_differentiableAt_abs_zero ?_
  refine (((Complex.reCLM.differentiableAt.comp (0 : ℝ)
    (hg.differentiableAt (by simp))).div_const (r / 2)).sub_const 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => ?_)
  simp [he, hr.ne']

/-- **Marked points count in smooth paths**: coordinates at the poles which jump make no smooth
path. -/
theorem not_isSmoothPath_jumpingPoles :
    ¬ PointedCurve.IsSmoothPath fun τ : ℝ =>
      polesCurve (if τ < 0 then 1 else 2) (by split_ifs <;> norm_num) := by
  rintro ⟨-, h⟩
  have hN : (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier) ∈
      polesSurface.points := MarkedSurface.mem_spherePoles.2 (Or.inl rfl)
  set σ := poleSign (MarkedSurface.sphereNorth : (ClosedOrientedManifold.sphere 2).carrier)
  obtain ⟨U, hU, -, hz⟩ := h 0 (Sum.inl ⟨_, hN⟩)
  obtain ⟨W, hWU, hW, h0⟩ := mem_nhds_iff.1 hU
  have hc : Continuous fun e : ℂ => ((0 : ℝ), poleInverse σ e) :=
    continuous_const.prodMk (contMDiff_poleInverse σ).continuous
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds
    (hW.mem_nhds (show ((0 : ℝ), poleInverse σ 0) ∈ W from (pole_eq ⟨_, hN⟩).symm ▸ h0)))
  set e : ℂ := ((r / 2 : ℝ) : ℂ) with he
  have hmem : ((0 : ℝ), poleInverse σ e) ∈ W := hball (by
    rw [Metric.mem_ball, dist_zero_right, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith)
  have hg : ContinuousAt (fun τ : ℝ => ((if τ < 0 then (1 : ℝ) else 2 : ℝ) : ℂ) * e) 0 := by
    refine ((hz.continuousOn.continuousAt (Filter.mem_of_superset (hW.mem_nhds hmem) hWU)).comp'
      (f := fun τ : ℝ => (τ, poleInverse σ e))
      (continuous_id.prodMk continuous_const).continuousAt).congr (Filter.Eventually.of_forall
        fun τ => ?_)
    refine (scaledChart_apply σ _ (poleInverse σ e)).trans ?_
    rw [poleCoordinate_poleInverse]
  have h1 : Filter.Tendsto (fun τ : ℝ => ((if τ < 0 then (1 : ℝ) else 2 : ℝ) : ℂ) * e) (𝓝[<] 0)
      (𝓝 ((1 : ℂ) * e)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ < 0)
    rw [if_pos hτ, Complex.ofReal_one]
  have := tendsto_nhds_unique h1 (hg.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [lt_irrefl, if_false, Complex.ofReal_ofNat] at this
  exact (by norm_num : (1 : ℂ) ≠ 2) (mul_right_cancel₀ (by simp [he, hr.ne']) this)

/-- **Example**: on the empty surface a pointed curve without points exists. -/
theorem exists_pointedCurve_empty : Nonempty (PointedCurve MarkedSurface.empty 0) := by
  have : IsEmpty MarkedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  let C : ComplexStructure MarkedSurface.empty.surface :=
    { chartedSpace := ChartedSpace.empty ℂ _
      isRiemannSurface := by
        let := ChartedSpace.empty ℂ MarkedSurface.empty.surface.carrier
        have : IsManifold 𝓘(ℂ) ω MarkedSurface.empty.surface.carrier :=
          isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e _ he _ => absurd he (Set.notMem_empty e)
        exact ⟨⟩
      contMDiffOn_chart := fun e he => absurd he (Set.notMem_empty e)
      preservesAt_chart := fun e he => absurd he (Set.notMem_empty e) }
  have hp : IsEmpty MarkedSurface.empty.points := ⟨fun p => Finset.notMem_empty _ p.2⟩
  exact ⟨⟨C, ⟨⟨⟨isEmptyElim, fun a => isEmptyElim a⟩, isEmptyElim⟩, isEmptyElim⟩,
    fun p => isEmptyElim p, fun x => (this.false x).elim, fun p => isEmptyElim p⟩⟩

/-- **The derivatives in time are true ones**: along a smooth path the coordinates at the points
have, near them, the time derivative which enters the speed of a motion. -/
theorem flowSpeed_coord_eq {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (t : ℝ) (V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y)
    (i : PointIndex S m) :
    ∀ᶠ y in 𝓝 ((c t).point i), ∃ d : ℂ, HasDerivAt (fun τ => (c τ).coord i y) d t ∧
      let w : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ((c t).coord i) y (V y)
      PointedCurve.flowSpeed (fun τ => (c τ).coord i) t V y = d + w := by
  obtain ⟨U, hU, -, hsm⟩ := hc.2 t i
  filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually
    (eventually_mem_nhds_iff.2 hU)] with y hy
  have h := (hsm.contMDiffAt hy).comp t (f := fun τ : ℝ => (τ, y))
    (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ⟨_, ((contMDiffAt_iff_contDiffAt.1 h).differentiableAt (by simp)).hasDerivAt, rfl⟩

/-- **The time derivatives of coordinate families are true ones**: near its point a coordinate
family of any path has the derivative in time which enters the speed of a motion. -/
theorem hasDerivAt_coordinateFamily {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
    {t : ℝ} {z : ℝ → S.surface.carrier → ℂ} {x : S.surface.carrier}
    (hz : PointedCurve.IsCoordinateFamilyAt c z t x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (fun τ => z τ y) (deriv (fun τ => z τ y) t) t :=
  (QuantisationTheory.ConformalBlocks.eventually_differentiableAt_of_isCoordinateFamilyAt hz).mono
    fun _ h => h.hasDerivAt

/-- **The field of a motion has its derivatives**: a motion is no arbitrary vector field, but a
smooth one off the points. -/
theorem contMDiffAt_motion {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : PointedCurve.IsMotion c t V ℓ)
    {x : S.surface.carrier} (hx : x ∉ Set.range (c t).point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 2) S.surface.carrier)) x :=
  QuantisationTheory.ConformalBlocks.contMDiffAt_of_isMotion h hx

/-- The sphere with one further point at the south pole, with the stereographic coordinate
there. -/
def southCurve : PointedCurve plainSphere 1 where
  complexStructure := roundComplex
  insertion := ⟨⟨⟨fun _ => poleInverse neg 0, Function.injective_of_subsingleton _⟩,
    fun _ => scaledChart neg one_ne_zero⟩, fun _ => ⟨scaledChart_mem_maximalAtlas neg one_ne_zero,
      (poleChart neg).map_target (Set.mem_univ 0), by
        show (1 : ℂ) * poleCoordinate neg (poleInverse neg 0) = 0
        rw [poleCoordinate_poleInverse, mul_zero]⟩⟩
  point_inl p := isEmptyElim p
  exists_point_mem x := ⟨Sum.inr 0,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      preconnectedSpace_sphere x).symm ▸ Set.mem_univ _⟩
  coord_ray p := isEmptyElim p

/-- **A motion sees the complex structure move**: on a smooth path the coordinates at the points
may stand still while the structure changes, and then the zero field is no motion. -/
theorem exists_moving_structure_not_isMotion_zero :
    ∃ c : ℝ → PointedCurve plainSphere 1, PointedCurve.IsSmoothPath c ∧
      (∀ i, ∀ᶠ q in 𝓝 ((0 : ℝ), (c 0).point i), (c q.1).coord i q.2 = (c 0).coord i q.2) ∧
      ¬ PointedCurve.IsMotion c 0 (fun _ => 0) 0 := by
  let r : ∀ p : (∅ : Finset (ClosedOrientedManifold.sphere 2).carrier),
      Module.RaySpace (TangentSpace (𝓡 2) (p : (ClosedOrientedManifold.sphere 2).carrier)) :=
    fun p => absurd p.2 (Finset.notMem_empty _)
  refine ⟨fun τ => southCurve.image (SphereTwistPath.twist r τ),
    SphereTwistPath.isSmoothPath_image _, fun i => ?_,
    QuantisationTheory.ConformalBlocks.not_isMotion_zero_twistPath southCurve
      (poleChart_mem_maximalAtlas pos) _⟩
  rw [pointIndex_plainSphere i]
  have hfix : ∀ (τ : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier), y.1 0 < -(1 / 2) →
      (SphereTwistPath.twist r τ).1 y = y := fun τ y hy =>
    Manifold.sphereAxisTwist_apply_of_cos_eq_one
      (θ := fun t => τ * Surface.twistAngle (1 / 2) t)
      (contDiff_const.mul (Surface.contDiff_twistAngle _))
      (by rw [Surface.twistAngle_of_le (by norm_num) hy.le, mul_zero, Real.cos_zero])
  have hsymm : ∀ (τ : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier), y.1 0 < -(1 / 2) →
      (SphereTwistPath.twist r τ).1.symm y = y := fun τ y hy =>
    (SphereTwistPath.twist r τ).1.injective
      (((SphereTwistPath.twist r τ).1.apply_symm_apply y).trans (hfix τ y hy).symm)
  have hsouth : (poleInverse neg 0).1 0 < -(1 / 2 : ℝ) := by
    rw [poleInverse_neg, MarkedSurface.sphereSouth_val_zero]
    norm_num
  have hopen : IsOpen {q : ℝ × plainSphere.surface.carrier | q.2.1 0 < -(1 / 2)} :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  filter_upwards [hopen.mem_nhds (show ((SphereTwistPath.twist r 0).1 (poleInverse neg 0)).1 0 <
    -(1 / 2 : ℝ) by rw [hfix 0 _ hsouth]; exact hsouth)] with q hq
  exact congrArg (scaledChart neg one_ne_zero) ((hsymm q.1 _ hq).trans (hsymm 0 _ hq).symm)

/-- **The two terms of a speed count with their relative sign**: along a path which moves the
complex structure, some field is a motion with zero series and its opposite is one with none. -/
theorem exists_isMotion_not_isMotion_neg :
    ∃ (c : ℝ → PointedCurve plainSphere 1)
      (v : ∀ w : plainSphere.surface.carrier, TangentSpace (𝓡 2) w),
      PointedCurve.IsMotion c 0 v 0 ∧ ∀ ℓ, ¬ PointedCurve.IsMotion c 0 (fun w => -v w) ℓ :=
  ⟨fun τ => southCurve.image (SphereTwistPath.twist _ τ),
    QuantisationTheory.ConformalBlocks.twistVelocity 0,
    QuantisationTheory.ConformalBlocks.isMotion_twistVelocity southCurve 0,
    QuantisationTheory.ConformalBlocks.not_isMotion_neg_twistVelocity southCurve⟩

/-- **Two motions at one time differ by a motion of the curve of that time**, by a field which is
meromorphic there. -/
theorem isMotion_sub {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m} {t : ℝ}
    {V W : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ k : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion c t V ℓ)
    (hW : PointedCurve.IsMotion c t W k) :
    PointedCurve.IsMotion (fun _ => c t) 0 (fun y => V y - W y) (ℓ - k) :=
  hV.sub hW

/-- **Each component needs a point of its own**: two spheres without marked points have no pointed
curve with one further point. -/
theorem isEmpty_pointedCurve_union : IsEmpty (PointedCurve (plainSphere.union plainSphere) 1) := by
  refine ⟨fun c => ?_⟩
  have : IsEmpty (plainSphere.union plainSphere).points :=
    ⟨fun p => Finset.notMem_empty p.1 p.2⟩
  obtain ⟨p | k, hk⟩ := c.exists_point_mem (Sum.inl (poleInverse pos 0))
  · exact isEmptyElim p
  obtain ⟨p | l, hl⟩ := c.exists_point_mem (Sum.inr (poleInverse pos 0))
  · exact isEmptyElim p
  obtain ⟨x, hx⟩ := isClopen_range_inl.connectedComponent_subset ⟨_, rfl⟩ hk
  obtain ⟨y, hy⟩ := isClopen_range_inr.connectedComponent_subset ⟨_, rfl⟩ hl
  exact Sum.inl_ne_inr (hx.trans (Subsingleton.elim k l ▸ hy.symm))

/-- The change of coordinate `w ↦ w / (1 - w)`, the identity to first order at the origin. -/
def bend : OpenPartialHomeomorph ℂ ℂ where
  toFun w := w / (1 - w)
  invFun w := w / (1 + w)
  source := {w | 1 - w ≠ 0}
  target := {w | 1 + w ≠ 0}
  map_source' w (hw : 1 - w ≠ 0) := by
    have h : 1 + w / (1 - w) = (1 - w)⁻¹ := by field_simp; ring
    exact h.trans_ne (inv_ne_zero hw)
  map_target' w (hw : 1 + w ≠ 0) := by
    have h : 1 - w / (1 + w) = (1 + w)⁻¹ := by field_simp; ring
    exact h.trans_ne (inv_ne_zero hw)
  left_inv' w (hw : 1 - w ≠ 0) := by field_simp; ring
  right_inv' w (hw : 1 + w ≠ 0) := by field_simp; ring
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := continuousOn_id.div (by fun_prop) fun _ h => h
  continuousOn_invFun := continuousOn_id.div (by fun_prop) fun _ h => h

theorem bend_mem_contDiffGroupoid : bend ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id]
  exact ⟨contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id) fun _ h => h.1,
    contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun _ h => h.1⟩

theorem hasFDerivAt_bend : HasFDerivAt bend (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).div ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    (by simp)).hasFDerivAt.restrictScalars ℝ
  exact h.congr_fderiv (by ext; simp)

/-- The coordinates `w / (1 - w)` have the same differentials at the points as the coordinates
`w`. -/
theorem mfderiv_bend_coord {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) (i : PointIndex S m)
    {x : S.surface.carrier} (hx : c.insertion.point i = x) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y => bend (c.coord i y)) x =
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i) x := by
  have hs : x ∈ (c.insertion.coord i).source := hx ▸ (c.insertion.2 i).2.1
  have h0 : c.coord i x = 0 :=
    (congrArg (c.insertion.coord i) hx).symm.trans (c.insertion.2 i).2.2
  have hd := ((contMDiffOn_of_isHolomorphicOn c.complexStructure (c.insertion.coord i).open_source
    fun y hy => ((contMDiffOn_of_mem_maximalAtlas (c.insertion.2 i).1).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hy)).mdifferentiableAt (by simp)).contMDiffAt
    ((c.insertion.coord i).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have hb : HasFDerivAt bend (ContinuousLinearMap.id ℝ ℂ) (c.coord i x) :=
    h0.symm ▸ hasFDerivAt_bend
  exact (hb.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv

/-- A pointed curve with the coordinates `w / (1 - w)` in place of `w`. -/
def bentCurve {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) : PointedCurve S m where
  complexStructure := c.complexStructure
  insertion := ⟨⟨c.insertion.1.1, fun i => c.insertion.coord i ≫ₕ bend⟩, fun i =>
    ⟨Manifold.trans_mem_maximalAtlas_of_mem_groupoid (c.insertion.2 i).1 bend_mem_contDiffGroupoid,
      ⟨(c.insertion.2 i).2.1, by
        show 1 - c.insertion.coord i (c.insertion.point i) ≠ 0
        rw [(c.insertion.2 i).2.2]; simp⟩, by
        show c.insertion.coord i (c.insertion.point i) / _ = 0
        rw [(c.insertion.2 i).2.2, zero_div]⟩⟩
  point_inl := c.point_inl
  exists_point_mem := c.exists_point_mem
  coord_ray p v hv hr :=
    (congrArg (fun w : ℂ => w.im = 0 ∧ 0 < w.re) (DFunLike.congr_fun
      (mfderiv_bend_coord c (Sum.inl p) (c.point_inl p)) v)).mpr (c.coord_ray p v hv hr)

/-- **Coordinates count beyond first order**: no curve with points is carried by the identity to the
curve with the coordinates `w / (1 - w)`, which have the same differentials at the points. -/
theorem not_isImage_bentCurve {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (i : PointIndex S m) :
    ¬ PointedCurve.IsImage ⟨_, MarkedSurface.Morphism.isMarkedDiffeo_refl S⟩ c (bentCurve c) := by
  intro h
  have key : ∀ᶠ y in 𝓝 (c.insertion.point i),
      bend (c.insertion.coord i y) = c.insertion.coord i y := by
    rcases i with p | k
    · rw [c.point_inl p]
      exact h.2.2.2 p
    · exact h.2.2.1 k
  obtain ⟨-, hs, h0⟩ := c.insertion.2 i
  have ht : (0 : ℂ) ∈ (c.insertion.coord i).target := h0 ▸ (c.insertion.coord i).map_source hs
  have hc : (c.insertion.coord i).symm 0 = c.insertion.point i :=
    h0 ▸ (c.insertion.coord i).left_inv hs
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, w = 0 := by
    filter_upwards [((c.insertion.coord i).continuousAt_symm ht).eventually (hc.symm ▸ key),
      (c.insertion.coord i).open_target.mem_nhds ht,
      bend.open_source.mem_nhds (show (1 : ℂ) - 0 ≠ 0 by simp)] with w hw hwt hws
    rw [(c.insertion.coord i).right_inv hwt, show bend w = w / (1 - w) from rfl,
      div_eq_iff hws] at hw
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hw)
  obtain ⟨w, hw, hw0⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ))).exists
  exact hw0 hw

end FarTopology.ConformalBlocks.MarkedCurveSanity

end
