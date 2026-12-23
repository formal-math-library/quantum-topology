/-
Tests of adapted and plumbed curves.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.OtherPoint
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.SewnCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Band
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Marked
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Periods
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.Shear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.SmallParameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PlumbedTorus.TurnedTorus

/-!
# Tests of plumbing

The sphere with `u`, `1 / u` at the poles and `u - 1` at `(1, 0, 0)` is adapted to exactly one map
of rays, and sews to the torus of a potential `ℓ` with coordinate `ℓ t + 2 π i s`, period `P`:
exactly for the parameter `exp (-P)`, which is less than one, and every smaller parameter has a
stretched torus.  A plumbed torus has the modulus `τ` with `t = exp (2 π i τ)`.  With Dehn twists
along the seam, with a full turn in either half of the band, with a collapse sheared away from the
discs, or with a rescaled coordinate at the further point or at a marked one, it does not.  Nor
does the sphere sew to the torus whose seam is turned by a quarter, and discs which hold the
further point are none.

Every plumbed curve is sewn by the rule `ξ η = t`: cut along a circle it is the old curve without
two discs, with a coordinate across the circle that is `ξ` on one side and `t / η` on the other.  So
it is the sewn curve of the sources, the old curve without two discs, whose circles are joined.

Off the torus, an adapted curve with another point on one of the two components has plumbed curves
for every glueing and for every parameter that leaves the discs disjoint.  For each parameter there
is only one, up to marked diffeomorphisms isotopic to the identity.
-/

noncomputable section

namespace FarTopology.ConformalBlocks.PlumbingTest

open Set Module Metric BordismB BordismB.MarkedSurface BordismB.SphereTorus PlumbedTorus
open Manifold (FlatTorus)
open scoped Manifold ContDiff Topology ComplexConjugate Real

attribute [local instance] PoleSphere.chartedSpace

/-- An unused choice of rays on the sphere. -/
def rays (_ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  planeRay 0

/-- An unused choice of rays on the torus. -/
def rays' (_ : FlatTorus 2) : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  planeRay 0

/-- The coordinates `u`, `1 / u` are adapted to the reflection of directions and to no other
map. -/
theorem isAdapted_iff
    (g : Module.RaySpace (EuclideanSpace ℝ (Fin 2)) → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    (sphereCurve rays).IsAdapted (p := northPoint 0 ∅ rays) (q := southPoint 0 ∅ rays) g ↔
      g = poleGlueingMap := by
  refine ⟨fun h => ?_, fun h => h ▸ differential_mul_pos rays⟩
  funext u
  induction u using Module.Ray.ind with
  | h v hv =>
    obtain ⟨v', hv', e'⟩ : ∃ v' hv', g (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv' :=
      ⟨_, _, (Module.Ray.someVector_ray _).symm⟩
    obtain ⟨v'', hv'', e''⟩ :
        ∃ v'' hv'', poleGlueingMap (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v'' hv'' :=
      ⟨_, _, (Module.Ray.someVector_ray _).symm⟩
    let D₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      coordinateDifferential ((sphereCurve rays).coord (Sum.inl (northPoint 0 ∅ rays))) north
    let D₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      coordinateDifferential ((sphereCurve rays).coord (Sum.inl (southPoint 0 ∅ rays))) south
    obtain ⟨a, ha, hva⟩ : ∃ a : ℝ, 0 < a ∧ D₁ v * D₂ v' = a := h v hv v' hv' e'
    obtain ⟨b, hb, hvb⟩ : ∃ b : ℝ, 0 < b ∧ D₁ v * D₂ v'' = b :=
      differential_mul_pos rays v hv v'' hv'' e''
    rw [e', e'', ray_eq_iff]
    have hinj : Function.Injective D₂ := fun x y hxy => by
      have hx : ∀ z, D₂ z = RoundSphere.planeCoordinate (southFrame.symm z) / 2 := fun z => by
        show coordinateDifferential (sphereCoord rays (Sum.inl (southPoint 0 ∅ rays))) south z = _
        rw [sphereCoord_south]
        conv_lhs => rw [← southFrame.apply_symm_apply z]
        exact differential_south _
      rw [hx, hx, div_left_inj' two_ne_zero] at hxy
      exact southFrame.symm.injective (RoundSphere.planeCoordinate.injective hxy)
    have key : D₂ v' = D₂ ((a / b) • v'') := by
      refine mul_left_cancel₀ (left_ne_zero_of_mul (a := D₁ v) (b := D₂ v'') ?_) ?_
      · rw [hvb]
        exact_mod_cast hb.ne'
      · rw [map_smul, Complex.real_smul, ← mul_assoc, mul_comm _ ((a / b : ℝ) : ℂ), mul_assoc, hva,
          hvb, ← Complex.ofReal_mul, div_mul_cancel₀ a hb.ne']
    rw [hinj key]
    exact SameRay.sameRay_pos_smul_left v'' (div_pos ha hb)

/-- The map which keeps the directions of the coordinates is not adapted. -/
theorem not_isAdapted_frames :
    ¬(sphereCurve rays).IsAdapted (p := northPoint 0 ∅ rays) (q := southPoint 0 ∅ rays)
      (Module.Ray.map (northFrame.symm.trans southFrame)) := by
  rw [isAdapted_iff]
  intro h
  have h1 := congrFun h (Module.Ray.map northFrame (planeRay (π / 2)))
  rw [poleGlueingMap_planeRay] at h1
  have h2 : planeRay (π / 2) = planeRay (-(π / 2)) := (Module.Ray.map southFrame).injective <| by
    refine Eq.trans ?_ h1
    rw [planeRay, Module.Ray.map_apply, Module.Ray.map_apply, Module.Ray.map_apply]
    simp
  obtain ⟨n, hn⟩ := (planeRay_eq_iff _ _).1 h2
  have h3 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos]
  have h4 := Int.cast_inj.1 h3
  omega

/-- Radius three quarters is a radius of plumbing. -/
theorem isPlumbingRadius_three_quarters :
    (sphereCurve rays).IsPlumbingRadius (northPoint 0 ∅ rays) (southPoint 0 ∅ rays) (3 / 4) :=
  isPlumbingRadius rays

/-- The unit discs meet and hold the further point. -/
theorem not_isPlumbingRadius_one :
    ¬(sphereCurve rays).IsPlumbingRadius (northPoint 0 ∅ rays) (southPoint 0 ∅ rays) 1 :=
  fun h => (lt_one_of_notMem rays fun he =>
    h.2.2.2.2 (Sum.inr 0) Sum.inr_ne_inl Sum.inr_ne_inl (Or.inl he)).false

/-- A radius of plumbing is less than one. -/
theorem lt_one_of_radius {δ : ℝ}
    (h : (sphereCurve rays).IsPlumbingRadius (northPoint 0 ∅ rays) (southPoint 0 ∅ rays) δ) :
    δ < 1 :=
  lt_one_of_notMem rays fun he =>
    h.2.2.2.2 (Sum.inr 0) Sum.inr_ne_inl Sum.inr_ne_inl (Or.inl he)

/-- The point of coordinate `1 / 2` on the sphere. -/
def innerPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (PoleSphere.chart RoundSphere.pos).symm (1 / 2)

/-- The coordinate `u - 1 / 2`. -/
def innerChart : OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  PoleSphere.chart RoundSphere.pos ≫ₕ
    (Homeomorph.addRight (-(1 / 2) : ℂ)).toOpenPartialHomeomorph

theorem innerPoint_mem : innerPoint ∈ (PoleSphere.chart RoundSphere.pos).source ∧
    PoleSphere.chart RoundSphere.pos innerPoint = 1 / 2 :=
  have h : (1 / 2 : ℂ) ∈ (PoleSphere.chart RoundSphere.pos).target := ⟨trivial, trivial⟩
  ⟨(PoleSphere.chart RoundSphere.pos).map_target h,
    (PoleSphere.chart RoundSphere.pos).right_inv h⟩

theorem innerPoint_notMem_poles : innerPoint ∉ poles := by
  rw [mem_poles]
  rintro (h | h)
  · have := innerPoint_mem.2
    rw [h, chart_north.1] at this
    norm_num at this
  · exact chart_south.2.2 (h ▸ innerPoint_mem.1)

/-- The sphere with the further point of coordinate `1 / 2`. -/
def innerCurve : PointedCurve (markedPoleSphere 0 ∅ rays) 1 where
  complexStructure := PoleSphere.complexStructure
  insertion := ⟨(⟨Sum.elim (fun p => p.1) fun _ => innerPoint, by
      rintro (⟨x, hx⟩ | i) (⟨x', hx'⟩ | i') h
      · exact congrArg Sum.inl (Subtype.ext h)
      · obtain rfl : x = innerPoint := h
        exact absurd (((mem_points_markedPoleSphere 0 ∅ rays).1 hx).resolve_right
          (Finset.notMem_empty _)) innerPoint_notMem_poles
      · obtain rfl : innerPoint = x' := h
        exact absurd (((mem_points_markedPoleSphere 0 ∅ rays).1 hx').resolve_right
          (Finset.notMem_empty _)) innerPoint_notMem_poles
      · exact congrArg Sum.inr (Subsingleton.elim i i')⟩,
    Sum.elim (fun p => sphereCoord rays (Sum.inl p)) fun _ => innerChart), fun i => by
      have := PoleSphere.isManifold
      rcases i with p | k
      · exact sphereCoord_spec rays (Sum.inl p)
      · refine ⟨PoleSphere.trans_mem_maximalAtlas (PoleSphere.mem_maximalAtlas _)
          ((differentiable_addRight _).1.mono (subset_univ _))
          ((differentiable_addRight _).2.mono (subset_univ _)),
          ⟨innerPoint_mem.1, mem_univ _⟩, ?_⟩
        change PoleSphere.chart RoundSphere.pos innerPoint + -(1 / 2) = 0
        rw [innerPoint_mem.2, add_neg_cancel]⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inr 0, (connectedComponent_sphere x).ge (mem_univ innerPoint)⟩
  coord_ray := (sphereCurve rays).coord_ray

/-- **The other points stay out**: discs which hold the further point give no radius. -/
theorem not_isPlumbingRadius_inner :
    ¬innerCurve.IsPlumbingRadius (northPoint 0 ∅ rays) (southPoint 0 ∅ rays) (3 / 4) := by
  intro h
  refine h.2.2.2.2 (Sum.inr 0) Sum.inr_ne_inl Sum.inr_ne_inl (Or.inl ?_)
  change innerPoint ∈ (sphereCoord rays (Sum.inl (northPoint 0 ∅ rays))).source ∩
    sphereCoord rays (Sum.inl (northPoint 0 ∅ rays)) ⁻¹' closedBall 0 (3 / 4)
  rw [sphereCoord_north]
  refine ⟨innerPoint_mem.1, mem_closedBall_zero_iff.2 ?_⟩
  rw [innerPoint_mem.2]
  norm_num

/-- The torus with coordinate `ℓ t + 2 π i s` is plumbed from the sphere with parameter
`exp (-P)`. -/
theorem isPlumbed_torus :
    (sphereCurve rays).IsPlumbed (glueing rays rays') parameter (torusCurve rays' 0) := by
  refine ⟨Real.exp_pos _, 3 / 4, 3 / 4 / 2, bandCoordinate 0, by norm_num, isPlumbingRadius rays,
    fun y hy => mdifferentiableAt_collapse rays hy, ⟨bijOn_bandCoordinate rays, fun y hy => ?_⟩,
    fun y hy => bandCoordinate_north rays hy, fun y hy => bandCoordinate_south rays hy,
    fun y hy => ⟨pinned_north rays rays' hy, pinned_south rays⟩,
    fun v hv => pinned_seam rays rays' v hv, fun y => (Finset.notMem_empty _ y.2).elim,
    fun i => ⟨midPoint_notMem_range_seam, collapse_midPoint,
      midChart_eventuallyEq rays rays' i⟩⟩
  obtain ⟨z, hz, rfl⟩ := (band_iff rays (by norm_num) (by norm_num) y).1 hy
  exact mdifferentiableAt_bandCoordinate (hz.trans (level_lt_half (by norm_num)))

/-- Plumbed curves exist for all small parameters. -/
theorem eventually_exists_isPlumbed_torus :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c' : PointedCurve (markedTorusWith ∅ rays') 1,
      (sphereCurve rays).IsPlumbed (glueing rays rays') t c' := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < parameter from Real.exp_pos _)] with t ht
  exact exists_isPlumbed_of_le rays rays' ht.1 ht.2.le

/-- The parameter is `exp (-P)` and nothing else, on the untwisted and the twisted tori. -/
theorem eq_parameter {k : ℤ} {t : ℝ}
    (h : (sphereCurve rays).IsPlumbed (glueing rays rays') t (torusCurve rays' k)) :
    t = parameter := by
  obtain ⟨-, δ, ρ, w, hρ, hr, hhol, ⟨-, hw⟩, hp, hq, -⟩ := h
  exact PlumbedTorus.parameter_eq rays hρ.1 hρ.2 (lt_one_of_radius hr) hhol hw hp hq

/-- The parameter gives the modulus: the holomorphic form of a plumbed torus with the integral
`2 π i` along the seam has the integral `-log t` across it, so that `t = exp (2 π i τ)`. -/
theorem exists_form_of_isPlumbed {t : ℝ}
    (h : (sphereCurve rays).IsPlumbed (glueing rays rays') t (torusCurve rays' 0)) :
    letI := PlumbedTorus.chartedSpace 0
    ∃ η ∈ holomorphicForms (FlatTorus 2),
      pathIntegral η (fun u : ℝ => FlatTorus.proj !₂[0, u]) = 2 * π * Complex.I ∧
        pathIntegral η (fun u : ℝ => FlatTorus.proj !₂[u, 0]) = -(Real.log t : ℂ) := by
  refine ⟨differential 0, differential_mem_holomorphicForms 0, ?_, ?_⟩
  · refine (pathIntegral_differential (k := 0) (l := fun u : ℝ => !₂[0, u])
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)).trans ?_
    simp [cylinder_apply]
  · refine (pathIntegral_differential (k := 0) (l := fun u : ℝ => !₂[u, 0])
      (contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop)).trans ?_
    rw [eq_parameter h, parameter, Real.log_exp]
    have hp := potential_add_one 0
    rw [zero_add] at hp
    simp [cylinder_apply, hp]

/-- Plumbing to the torus happens exactly for the parameter `exp (-P)`. -/
theorem isPlumbed_iff (t : ℝ) :
    (sphereCurve rays).IsPlumbed (glueing rays rays') t (torusCurve rays' 0) ↔ t = parameter :=
  ⟨eq_parameter, fun h => h ▸ isPlumbed_torus⟩

/-- The parameter lies between zero and one. -/
theorem parameter_mem_Ioo : parameter ∈ Ioo (0 : ℝ) 1 := by
  have h := strictMono_potential (zero_lt_one' ℝ)
  have e := potential_add_one 0
  rw [zero_add] at e
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩

/-- A torus with Dehn twists along the seam is plumbed for no parameter. -/
theorem not_isPlumbed_twist {k : ℤ} (hk : k ≠ 0) (t : ℝ) :
    ¬(sphereCurve rays).IsPlumbed (glueing rays rays') t (torusCurve rays' k) := by
  rintro ⟨-, δ, ρ, w, hρ, hr, hhol, ⟨-, hw⟩, hp, -, hpin, hseam, -⟩
  exact not_pinned_twist rays hk hρ.1 hρ.2 (lt_one_of_radius hr) hhol hw hp ⟨hpin, hseam⟩

/-- With a collapse which shears the sphere between the poles and the further point the torus is
plumbed for no parameter: off the discs the collapse is holomorphic, and inside them the argument
is pinned. -/
theorem not_isPlumbed_sheared (t : ℝ) :
    ¬(sphereCurve rays).IsPlumbed (shearedGlueing rays rays' midShear) t (torusCurve rays' 0) := by
  rintro ⟨-, δ, ρ, w, hρ, hr, hhol, ⟨-, hw⟩, hp, -, hpin, -⟩
  exact not_pinned_shear rays midShear (x := 1 / 8) ⟨by norm_num, by norm_num⟩ angle_eighth
    hρ.1 hρ.2 (lt_one_of_radius hr) hhol hw hp hpin

/-- With a full turn inside the disc at either of the two points the torus is plumbed for no
parameter: the argument is pinned in both halves of the band. -/
theorem not_isPlumbed_capShear (σ : RoundSphere.Sign) (t : ℝ) :
    ¬(sphereCurve rays).IsPlumbed (shearedGlueing rays rays' (capShear σ)) t
      (torusCurve rays' 0) := by
  rintro ⟨-, δ, ρ, w, hρ, hr, hhol, ⟨-, hw⟩, hp, -, hpin, -⟩
  have hσ : (σ : ℝ) * σ = 1 := by rcases σ.2 with h | h <;> rw [h] <;> norm_num
  exact not_pinned_shear rays (capShear σ) (x := σ * (17 / 20))
    (by rcases σ.2 with h | h <;> rw [h] <;> norm_num)
    (capAngle_eq_pi (by rw [← mul_assoc, hσ, one_mul])) hρ.1 hρ.2 (lt_one_of_radius hr) hhol hw hp
    hpin

/-- **The parameter is real**: the torus with its seam turned by a quarter is plumbed for no
parameter. -/
theorem not_isPlumbed_turned (t : ℝ) :
    ¬(sphereCurve rays).IsPlumbed (glueing rays rays') t (turnedCurve rays') := by
  rintro ⟨-, δ, ρ, w, hρ, hr, hhol, ⟨-, hw⟩, hp, hq, -⟩
  exact not_plumbed_turned rays hρ.1 hρ.2 (lt_one_of_radius hr) hhol hw hp hq

/-- The coordinate of the torus at the further point, doubled. -/
def doubledChart : OpenPartialHomeomorph (FlatTorus 2) ℂ :=
  midChart 0 ≫ₕ (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

/-- The torus with the doubled coordinate. -/
def doubledCurve : PointedCurve (markedTorusWith ∅ rays') 1 :=
  { torusCurve rays' 0 with
    insertion := ⟨((torusCurve rays' 0).insertion.1.1, fun _ => doubledChart), fun i => by
      let := PlumbedTorus.chartedSpace 0
      have := PlumbedTorus.isManifold (k := 0)
      rcases i with p | i
      · exact (Finset.notMem_empty _ p.2).elim
      · obtain ⟨h1, h2, h3⟩ := midChart_spec (k := 0)
        refine ⟨PoleSphere.trans_mem_maximalAtlas h1
          (differentiable_id.const_mul 2).differentiableOn
          (differentiable_id.const_mul (2 : ℂ)⁻¹).differentiableOn, ⟨h2, trivial⟩, ?_⟩
        show 2 * midChart 0 midPoint = 0
        rw [h3, mul_zero]⟩
    coord_ray := fun p => (Finset.notMem_empty _ p.2).elim }

/-- The curve with the doubled coordinate is not plumbed: coordinates are transported. -/
theorem not_isPlumbed_doubled (t : ℝ) :
    ¬(sphereCurve rays).IsPlumbed (glueing rays rays') t doubledCurve := by
  rintro ⟨-, δ, ρ, w, -, -, -, -, -, -, -, -, -, h⟩
  have h1 := (h 0).2.2
  have h2 := midChart_eventuallyEq (k := 0) rays rays' 0
  have hsrc := (midChart 0).open_source.mem_nhds (midChart_spec (k := 0)).2.1
  have h0 : ∀ᶠ q in 𝓝 midPoint, midChart 0 q = 0 := by
    filter_upwards [h1, h2] with q e1 e2
    have e : 2 * midChart 0 q = midChart 0 q := e1.trans e2.symm
    linear_combination e
  obtain ⟨W, hW, hWo, hWm⟩ := eventually_nhds_iff.1 (h0.and hsrc)
  have hsub : midChart 0 '' W ⊆ {0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hW q hq).1
  have hop := (midChart 0).isOpen_image_of_subset_source hWo fun q hq => (hW q hq).2
  exact not_isOpen_singleton (0 : ℂ)
    (hsub.antisymm (singleton_subset_iff.2 ⟨midPoint, hWm, (hW _ hWm).1⟩) ▸ hop)

/-- With a marked point in place of the further point the torus is plumbed exactly when the
coordinate at this point is the transported one. -/
theorem isPlumbed_marked_iff {a : ℝ} (ha : 0 < a) :
    markedSphereCurve.IsPlumbed markedGlueing parameter (markedTorusCurve a ha) ↔ a = 1 := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ => (markedCurve_coord_iff ha).1 h,
    fun h => ?_⟩
  refine ⟨Real.exp_pos _, 3 / 4, 3 / 4 / 2, bandCoordinate 0, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
    fun v hv => ?_, (markedCurve_coord_iff ha).2 h, fun k => k.elim0⟩ <;>
    simp only [PointedCurve.IsPlumbingRadius, PointedCurve.coordPreimage, ↓markedPreimage_north,
      ↓markedPreimage_south, markedTarget_north, markedTarget_south, markedCurve_coord_north,
      markedCurve_coord_south]
  · obtain ⟨h0, h1, h2, h3, -⟩ := PlumbedTorus.isPlumbingRadius markedRay
    exact ⟨h0, h1, h2, h3,
      fun i hp hq => markedPoint_notMem hp hq⟩
  · exact fun y hy => mdifferentiableAt_collapse markedRay hy
  · refine ⟨bijOn_bandCoordinate markedRay, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (band_iff markedRay (by norm_num) (by norm_num) y).1 hy
    exact mdifferentiableAt_bandCoordinate (hz.trans (level_lt_half (by norm_num)))
  · exact fun y hy => bandCoordinate_north markedRay hy
  · exact fun y hy => bandCoordinate_south markedRay hy
  · exact fun y hy => ⟨pinned_north markedRay markedRay' hy, pinned_south markedRay⟩
  · exact pinned_seam markedRay markedRay' v hv

section Sewing

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  (G : S.Glueing p q g S') {c : PointedCurve S m}

/-- **The plumbed curve is the sewn curve of the sources.**  Remove from `c` the discs `|ξ| < √t`
and `|η| < √t` and join the points of the two circles with `ξ η = t`.  The quotient is the plumbed
curve `c'`: the homeomorphism comes from a map `f` that is holomorphic up to the circles and beyond
them, and respects the points and the coordinates. -/
theorem exists_homeomorph_sewn {t : ℝ} {c' : PointedCurve S' m} (h : c.IsPlumbed G t c') :
    let C : Set S.surface.carrier := (c.coordPreimage (Sum.inl p) (ball 0 √t) ∪
      c.coordPreimage (Sum.inl q) (ball 0 √t))ᶜ
    ∃ (e : Quot (fun x y : C => x.1 ∈ c.coordDomain (Sum.inl p) ∧ y.1 ∈ c.coordDomain (Sum.inl q) ∧
        c.coord (Sum.inl p) x * c.coord (Sum.inl q) y = t) ≃ₜ S'.surface.carrier)
      (f : S.surface.carrier → S'.surface.carrier),
      (∀ x, e (Quot.mk _ x) = f x) ∧
      (∀ x ∈ C, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
        (M' := c'.complexStructure.Curve) f x) ∧
      (∀ (y : S'.points) (x : S.points), G.collapse y = x →
        f x = y ∧ c'.coord (Sum.inl y) ∘ f =ᶠ[𝓝 (x : S.surface.carrier)] c.coord (Sum.inl x)) ∧
      ∀ k, f (c.point (Sum.inr k)) = c'.point (Sum.inr k) ∧
        c'.coord (Sum.inr k) ∘ f =ᶠ[𝓝 (c.point (Sum.inr k))] c.coord (Sum.inr k) := by
  obtain ⟨e, f, δ, he, hf, -, -, -, hpts, hk⟩ := PointedCurve.IsPlumbed.exists_homeomorph_sewn h
  exact ⟨e, f, he, hf, hpts, hk⟩

/-- **Plumbing is conformal sewing by `ξ η = t`.**  Cut along a circle, the plumbed curve is the
old one without the closed discs `|ξ| ≤ √t` and `|η| ≤ √t`, and a holomorphic coordinate `w` across
the circle is `ξ` on the one side and `t / η` on the other. -/
theorem exists_cut {t : ℝ} {c' : PointedCurve S' m} (h : c.IsPlumbed G t c') :
    ∃ (δ : ℝ) (w : S'.surface.carrier → ℂ) (A : Set S'.surface.carrier)
      (r : S'.surface.carrier → S.surface.carrier),
      √t < δ ∧ BijOn w A {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} ∧ c'.complexStructure.IsHolomorphicOn w A ∧
      BijOn r {y | y ∈ A → ‖w y‖ ≠ √t}
        (c.coordPreimage (Sum.inl p) (closedBall 0 √t) ∪
          c.coordPreimage (Sum.inl q) (closedBall 0 √t))ᶜ ∧
      (∀ y, (y ∈ A → ‖w y‖ ≠ √t) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (M := c'.complexStructure.Curve) (M' := c.complexStructure.Curve) r y) ∧
      (∀ y ∈ A, √t < ‖w y‖ →
        r y ∈ c.coordDomain (Sum.inl p) ∧ c.coord (Sum.inl p) (r y) = w y) ∧
      ∀ y ∈ A, ‖w y‖ < √t →
        r y ∈ c.coordDomain (Sum.inl q) ∧ w y * c.coord (Sum.inl q) (r y) = t := by
  classical
  obtain ⟨ht, δ, ρ, hrad, hρ, hρδ, h4, hext⟩ := PointedCurve.IsPlumbed.exists_data h
  obtain ⟨w, hhol, ⟨hbij, hw⟩, hcp, hcq, -, -⟩ := hext δ ρ le_rfl le_rfl hρδ hrad
  have hδ : 0 < δ := hrad.1
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  have hs : √t ≤ ρ := Real.sqrt_le_iff.2 ⟨hρ.le, h4⟩
  have hsδ : √t < δ := hs.trans_lt hρδ
  have htδ : t / δ < √t := by
    rw [div_lt_iff₀ hδ]; nlinarith
  set Dp := c.coordPreimage (Sum.inl p) (ball 0 δ) with hDp
  set Dq := c.coordPreimage (Sum.inl q) (ball 0 δ) with hDq
  set A := G.collapse ⁻¹' (Dp ∪ Dq) with hA
  have hAo : IsOpen A := PointedCurve.isOpen_band G c hδ
  have hdis : ∀ {x U V}, U ⊆ closedBall (0 : ℂ) δ → V ⊆ closedBall (0 : ℂ) δ →
      x ∈ c.coordPreimage (Sum.inl p) U → x ∉ c.coordPreimage (Sum.inl q) V :=
    fun hU hV hx => hrad.notMem_right hU hV hx
  have hbc : ball (0 : ℂ) δ ⊆ closedBall 0 δ := ball_subset_closedBall
  have hsc : closedBall (0 : ℂ) √t ⊆ ball 0 δ := closedBall_subset_ball hsδ
  let r : S'.surface.carrier → S.surface.carrier := fun y =>
    if y ∈ A then (if √t ≤ ‖w y‖ then c.coordInv (Sum.inl p) (w y)
      else c.coordInv (Sum.inl q) (t / w y)) else G.collapse y
  have hrp : ∀ y ∈ A, √t ≤ ‖w y‖ → r y = c.coordInv (Sum.inl p) (w y) := fun y hy h1 => by
    simp only [r, if_pos hy, if_pos h1]
  have hrq : ∀ y ∈ A, ‖w y‖ < √t → r y = c.coordInv (Sum.inl q) (t / w y) := fun y hy h1 => by
    simp only [r, if_pos hy, if_neg h1.not_ge]
  have hro : ∀ y ∉ A, r y = G.collapse y := fun y hy => if_neg hy
  have hw0 : ∀ y ∈ A, w y ≠ 0 := fun y hy h0 => by
    have := (hbij.mapsTo hy).1
    rw [h0, norm_zero] at this
    exact absurd this (by positivity : (0 : ℝ) ≤ t / δ).not_gt
  -- the two sides of the circle
  have hP : ∀ y ∈ A, √t ≤ ‖w y‖ → r y ∈ Dp ∧ c.coord (Sum.inl p) (r y) = w y := by
    intro y hy h1
    have hb : w y ∈ ball (0 : ℂ) δ := mem_ball_zero_iff.2 (hbij.mapsTo hy).2
    have hT := hrad.2.1 (hbc hb)
    have e : c.coord (Sum.inl p) (r y) = w y := by
      rw [hrp y hy h1]; exact (c.insertion.coord (Sum.inl p)).right_inv hT
    refine ⟨⟨?_, show c.coord (Sum.inl p) (r y) ∈ _ from e ▸ hb⟩, e⟩
    rw [hrp y hy h1]; exact (c.insertion.coord (Sum.inl p)).map_target hT
  have hQ : ∀ y ∈ A, ‖w y‖ < √t → r y ∈ Dq ∧ c.coord (Sum.inl q) (r y) = t / w y := by
    intro y hy h1
    have hwpos : 0 < ‖w y‖ := norm_pos_iff.2 (hw0 y hy)
    have hb : (t : ℂ) / w y ∈ ball (0 : ℂ) δ := mem_ball_zero_iff.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_lt_iff₀ hwpos]
      have := (div_lt_iff₀ hδ).1 (hbij.mapsTo hy).1
      linarith)
    have hT := hrad.2.2.1 (hbc hb)
    have e : c.coord (Sum.inl q) (r y) = t / w y := by
      rw [hrq y hy h1]; exact (c.insertion.coord (Sum.inl q)).right_inv hT
    refine ⟨⟨?_, show c.coord (Sum.inl q) (r y) ∈ _ from e ▸ hb⟩, e⟩
    rw [hrq y hy h1]; exact (c.insertion.coord (Sum.inl q)).map_target hT
  -- outside the discs of radius `ρ` the map is the collapse
  have hC : ∀ y, G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
      c.coordPreimage (Sum.inl q) (closedBall 0 ρ) → r y = G.collapse y := by
    intro y hy
    by_cases hyA : y ∈ A
    · rcases hyA with hp | hq
      · have hp' : G.collapse y ∈ c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) :=
          ⟨hp.1, hp.2, fun h' => hy (Or.inl ⟨hp.1, h'⟩)⟩
        have e := hcp y hp'
        have hn : √t ≤ ‖w y‖ := by
          rw [e]; exact hs.trans (not_le.1 fun h' => hp'.2.2 (mem_closedBall_zero_iff.2 h')).le
        rw [hrp y (Or.inl hp) hn, e]
        exact (c.insertion.coord (Sum.inl p)).left_inv hp.1
      · have hq' : G.collapse y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) :=
          ⟨hq.1, hq.2, fun h' => hy (Or.inr ⟨hq.1, h'⟩)⟩
        have e := hcq y hq'
        have hη : ρ < ‖c.coord (Sum.inl q) (G.collapse y)‖ :=
          not_le.1 fun h' => hq'.2.2 (mem_closedBall_zero_iff.2 h')
        have hη0 : c.coord (Sum.inl q) (G.collapse y) ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hη; linarith
        have hn : ‖w y‖ < √t := by
          rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le,
            div_lt_iff₀ (norm_pos_iff.2 hη0)]
          nlinarith
        rw [hrq y (Or.inr hq) hn, e, div_div_cancel₀ (by exact_mod_cast ht.ne')]
        exact (c.insertion.coord (Sum.inl q)).left_inv hq.1
    · exact hro y hyA
  have hseam : ∀ y ∈ range G.seam, y ∈ A := fun y hy => by
    refine Or.inl ?_
    rw [(G.mem_range_seam_iff y).1 hy]
    exact c.marked_mem_coordPreimage p (mem_ball_self hδ)
  refine ⟨δ, w, A, r, hsδ, hbij, hw, ⟨?_, ?_, ?_⟩, ?_,
    fun y hy h1 => ⟨(hP y hy h1.le).1.1, (hP y hy h1.le).2⟩, fun y hy h1 =>
      ⟨(hQ y hy h1).1.1, by rw [(hQ y hy h1).2, mul_div_cancel₀ _ (hw0 y hy)]⟩⟩
  · intro y hy
    by_cases hyA : y ∈ A
    · rcases lt_or_gt_of_ne (hy hyA) with h1 | h1
      · obtain ⟨h2, h3⟩ := hQ y hyA h1
        rintro (h' | h')
        · exact hdis (hsc.trans hbc) hbc h' h2
        · have h4 : ‖c.coord (Sum.inl q) (r y)‖ ≤ √t := mem_closedBall_zero_iff.1 h'.2
          rw [h3, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le,
            div_le_iff₀ (norm_pos_iff.2 (hw0 y hyA))] at h4
          nlinarith
      · obtain ⟨h2, h3⟩ := hP y hyA h1.le
        rintro (h' | h')
        · have h4 : ‖c.coord (Sum.inl p) (r y)‖ ≤ √t := mem_closedBall_zero_iff.1 h'.2
          rw [h3] at h4
          exact h4.not_gt h1
        · exact hdis hbc (hsc.trans hbc) h2 h'
    · rw [hro y hyA]
      exact fun h' => hyA (h'.imp (fun h => ⟨h.1, hsc h.2⟩) fun h => ⟨h.1, hsc h.2⟩)
  · have hin : ∀ y ∈ A, (y ∈ A → ‖w y‖ ≠ √t) → r y ∈ Dp ∪ Dq := fun y hyA hy =>
      (lt_or_gt_of_ne (hy hyA)).elim (fun h1 => Or.inr (hQ y hyA h1).1)
        fun h1 => Or.inl (hP y hyA h1.le).1
    intro y hy y' hy' e
    by_cases hyA : y ∈ A <;> by_cases hyA' : y' ∈ A
    · refine hbij.injOn hyA hyA' ?_
      rcases lt_or_gt_of_ne (hy hyA) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (hy' hyA') with h1' | h1'
      · have h2 := (hQ y hyA h1).2
        rw [e, (hQ y' hyA' h1').2, div_eq_div_iff (hw0 y' hyA') (hw0 y hyA)] at h2
        exact mul_left_cancel₀ (by exact_mod_cast ht.ne') h2
      · exact absurd (e ▸ (hQ y hyA h1).1) (hdis hbc hbc (hP y' hyA' h1'.le).1)
      · exact absurd (e ▸ (hQ y' hyA' h1').1) (hdis hbc hbc (hP y hyA h1.le).1)
      · rw [← (hP y hyA h1.le).2, e, (hP y' hyA' h1'.le).2]
    · exact absurd (show G.collapse y' ∈ Dp ∪ Dq by
        rw [← hro y' hyA', ← e]; exact hin y hyA hy) hyA'
    · exact absurd (show G.collapse y ∈ Dp ∪ Dq by
        rw [← hro y hyA, e]; exact hin y' hyA' hy') hyA
    · rw [hro y hyA, hro y' hyA'] at e
      exact G.bijOn_collapse.injOn (fun h => hyA (hseam y h)) (fun h => hyA' (hseam y' h)) e
  · intro x hx
    by_cases hxp : x ∈ Dp
    · have h1 : √t < ‖c.coord (Sum.inl p) x‖ :=
        not_le.1 fun h' => hx (Or.inl ⟨hxp.1, mem_closedBall_zero_iff.2 h'⟩)
      obtain ⟨y, hyA, hy⟩ := hbij.surjOn (show c.coord (Sum.inl p) x ∈ _ from
        ⟨htδ.trans h1, mem_ball_zero_iff.1 hxp.2⟩)
      refine ⟨y, fun _ => hy ▸ h1.ne', ?_⟩
      rw [hrp y hyA (hy ▸ h1.le), hy]
      exact (c.insertion.coord (Sum.inl p)).left_inv hxp.1
    by_cases hxq : x ∈ Dq
    · have h1 : √t < ‖c.coord (Sum.inl q) x‖ :=
        not_le.1 fun h' => hx (Or.inr ⟨hxq.1, mem_closedBall_zero_iff.2 h'⟩)
      have h0 : 0 < ‖c.coord (Sum.inl q) x‖ := hs0.trans h1
      have hn : ‖(t : ℂ) / c.coord (Sum.inl q) x‖ = t / ‖c.coord (Sum.inl q) x‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have h2 : ‖(t : ℂ) / c.coord (Sum.inl q) x‖ < √t := by
        rw [hn, div_lt_iff₀ h0]; nlinarith
      obtain ⟨y, hyA, hy⟩ := hbij.surjOn (show (t : ℂ) / c.coord (Sum.inl q) x ∈ _ from
        ⟨by rw [hn]; exact div_lt_div_of_pos_left ht h0 (mem_ball_zero_iff.1 hxq.2),
          h2.trans hsδ⟩)
      refine ⟨y, fun _ => hy ▸ h2.ne, ?_⟩
      rw [hrq y hyA (hy ▸ h2), hy, div_div_cancel₀ (by exact_mod_cast ht.ne')]
      exact (c.insertion.coord (Sum.inl q)).left_inv hxq.1
    · have hpq : x ∈ ({(p : S.surface.carrier), (q : S.surface.carrier)} : Set _)ᶜ := by
        rintro (rfl | rfl)
        · exact hxp (c.marked_mem_coordPreimage p (mem_ball_self hδ))
        · exact hxq (c.marked_mem_coordPreimage q (mem_ball_self hδ))
      obtain ⟨y, -, rfl⟩ := G.bijOn_collapse.surjOn hpq
      have hyA : y ∉ A := fun h => h.elim hxp hxq
      exact ⟨y, fun h => absurd h hyA, hro y hyA⟩
  · intro y hy
    have hinv : ∀ i : PointIndex S m, ∀ z ∈ (c.insertion.coord i).target,
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := c.complexStructure.Curve) (c.coordInv i) z :=
      fun i z hz => ((contMDiffOn_symm_of_mem_maximalAtlas (c.insertion.2 i).1).contMDiffAt
        ((c.insertion.coord i).open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    by_cases hyD : G.collapse y ∈ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
        c.coordPreimage (Sum.inl q) (closedBall 0 ρ)
    · have hyA : y ∈ A := hyD.imp
        (fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
        fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩
      have hwy := hw y hyA
      rcases lt_or_gt_of_ne (hy hyA) with h1 | h1
      · have hT : (t : ℂ) / w y ∈ (c.insertion.coord (Sum.inl q)).target :=
          hrad.2.2.1 (hbc ((hQ y hyA h1).2 ▸ (hQ y hyA h1).1.2))
        have hd : DifferentiableAt ℂ (fun z : ℂ => (t : ℂ) / z) (w y) := by
          fun_prop (disch := exact hw0 y hyA)
        have hq : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
            (M' := c.complexStructure.Curve) (fun y' => c.coordInv (Sum.inl q) (t / w y')) y :=
          MDifferentiableAt.comp (M := c'.complexStructure.Curve) (M' := ℂ)
            (M'' := c.complexStructure.Curve) y (hinv _ _ hT)
            (MDifferentiableAt.comp (M := c'.complexStructure.Curve) (M' := ℂ) y
              hd.mdifferentiableAt hwy)
        refine hq.congr_of_eventuallyEq ?_
        filter_upwards [hAo.mem_nhds hyA, hwy.continuousAt.norm.eventually_lt
          continuousAt_const h1] with y' h2 h3 using hrq y' h2 h3
      · have hT : w y ∈ (c.insertion.coord (Sum.inl p)).target :=
          hrad.2.1 (hbc (mem_ball_zero_iff.2 (hbij.mapsTo hyA).2))
        have hp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
            (M' := c.complexStructure.Curve) (fun y' => c.coordInv (Sum.inl p) (w y')) y :=
          MDifferentiableAt.comp (M := c'.complexStructure.Curve) (M' := ℂ)
            (M'' := c.complexStructure.Curve) y (hinv _ _ hT) hwy
        refine hp.congr_of_eventuallyEq ?_
        filter_upwards [hAo.mem_nhds hyA, continuousAt_const.eventually_lt
          hwy.continuousAt.norm h1] with y' h2 h3 using hrp y' h2 h3.le
    · have hsub : closedBall (0 : ℂ) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall hρδ.le
      have hcl' : ∀ i : PointIndex S m, closedBall 0 ρ ⊆ (c.insertion.coord i).target →
          IsClosed (c.coordPreimage i (closedBall 0 ρ)) := fun i hi => by
        have e : c.coordPreimage i (closedBall 0 ρ) =
            (c.insertion.coord i).symm '' closedBall 0 ρ :=
          ((c.insertion.coord i).symm_image_eq_source_inter_preimage hi).symm
        rw [e]
        exact ((isCompact_closedBall _ _).image_of_continuousOn
          ((c.insertion.coord i).continuousOn_symm.mono hi)).isClosed
      have hcl := (hcl' (Sum.inl p) (hsub.trans hrad.2.1)).union
        (hcl' (Sum.inl q) (hsub.trans hrad.2.2.1))
      exact (hhol y hyD).congr_of_eventuallyEq (((hhol y hyD).continuousAt.eventually
        (hcl.isOpen_compl.mem_nhds hyD)).mono hC)

end Sewing

section General

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  (G : S.Glueing p q g S') {c : PointedCurve S m} (hc : c.IsAdapted g)

include hc

/-- For any glueing, an adapted curve with a further point on each component is plumbed with
every small parameter. -/
theorem eventually_exists_isPlumbed
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c' : PointedCurve S' m, c.IsPlumbed G t c' :=
  PointedCurve.eventually_exists_isPlumbed G c hc hp

/-- **When plumbed curves exist**: for each parameter below the square of a radius of disjoint
discs, an adapted curve has plumbed curves if and only if one of the two components has another
point. -/
theorem exists_isPlumbed_iff {t δ : ℝ} (hδ : c.IsPlumbingRadius p q δ) (ht : 0 < t)
    (htδ : t < δ ^ 2) : (∃ c' : PointedCurve S' m, c.IsPlumbed G t c') ↔
      ∃ i, i ≠ Sum.inl p ∧ i ≠ Sum.inl q ∧ c.point i ∈
        connectedComponent (p : S.surface.carrier) ∪
          connectedComponent (q : S.surface.carrier) :=
  PointedCurve.exists_isPlumbed_iff G hc hδ ht htδ

/-- **The choices are harmless**: two curves plumbed with the same parameter differ by a
diffeomorphism isotopic to the identity, whatever radii and band coordinates they were found
with. -/
theorem exists_isImage_isotopic {t : ℝ} {c₁ c₂ : PointedCurve S' m}
    (h₁ : c.IsPlumbed G t c₁) (h₂ : c.IsPlumbed G t c₂) :
    ∃ φ : Morphism.MarkedDiffeo S' S',
      Morphism.Isotopic φ ⟨_, Morphism.isMarkedDiffeo_refl S'⟩ ∧ PointedCurve.IsImage φ c₁ c₂ :=
  PointedCurve.IsPlumbed.exists_isImage_isotopic hc h₁ h₂

end General

end FarTopology.ConformalBlocks.PlumbingTest

end
