/-
Properties of the solid torus, the longitude and the spanning disc of the exterior of the unknot.
-/
import Canon.Published3.Manifold3.UnknotExterior
import Canon.Lemmas.Knot.GreatCircleTubes

/-!
# The exterior of the unknot: properties

The solid torus `D² × S¹` has the boundary torus of the exterior as its boundary and the great
circle `x₀ = x₁ = 0` as its core. The longitude of the unknot is the parallel of its zero-framed
tube; it is the curve `∂D² × {1}` of the solid torus, it is contractible in the exterior, and it is
the boundary of the spanning disc `D² × {1}`.
-/

namespace Published3.UnknotExterior

open Metric Topology

private theorem coe_fst (y : closedBall (0 : ℂ) 1 × Circle) :
    (⟨(Surgery.Unknot.exteriorHomeo y).1.1 0, (Surgery.Unknot.exteriorHomeo y).1.1 1⟩ : ℂ) =
      y.1 / √2 := by
  rw [Surgery.Unknot.coe_exteriorHomeo]
  exact Complex.ext rfl rfl

private theorem coe_snd (y : closedBall (0 : ℂ) 1 × Circle) :
    (⟨(Surgery.Unknot.exteriorHomeo y).1.1 2, (Surgery.Unknot.exteriorHomeo y).1.1 3⟩ : ℂ) =
      Complex.cliffordRadius y.1 * y.2 := by
  rw [Surgery.Unknot.coe_exteriorHomeo]
  exact Complex.ext rfl rfl

/-- The coordinate in the disc is `√2 z₁`. -/
theorem coe_homeomorphSolidTorus_fst (x : (Knot.SphereTube.tube 0).exterior) :
    ((homeomorphSolidTorus x).1 : ℂ) = √2 * ⟨x.1.1 0, x.1.1 1⟩ := by
  obtain ⟨y, rfl⟩ := Surgery.Unknot.exteriorHomeo.surjective x
  rw [coe_fst, mul_div_cancel₀ _ (by simp)]
  exact congrArg (fun p => (p.1 : ℂ)) (Surgery.Unknot.exteriorHomeo.symm_apply_apply y)

/-- The coordinate in the circle has the direction of `z₂`. -/
theorem norm_mul_homeomorphSolidTorus_snd (x : (Knot.SphereTube.tube 0).exterior) :
    ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ * ((homeomorphSolidTorus x).2 : ℂ) = ⟨x.1.1 2, x.1.1 3⟩ := by
  obtain ⟨y, rfl⟩ := Surgery.Unknot.exteriorHomeo.surjective x
  have h : homeomorphSolidTorus (Surgery.Unknot.exteriorHomeo y) = y :=
    Surgery.Unknot.exteriorHomeo.symm_apply_apply y
  rw [coe_snd, h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Complex.cliffordRadius_pos y.1).le]

/-- The boundary torus of the exterior corresponds to the boundary `∂D² × S¹` of the solid torus. -/
theorem mem_boundaryTorus_iff (x : (Knot.SphereTube.tube 0).exterior) :
    x.1 ∈ (Knot.SphereTube.tube 0).boundaryTorus 0 ↔ ‖((homeomorphSolidTorus x).1 : ℂ)‖ = 1 := by
  obtain ⟨y, rfl⟩ := Surgery.Unknot.exteriorHomeo.surjective x
  have h : homeomorphSolidTorus (Surgery.Unknot.exteriorHomeo y) = y :=
    Surgery.Unknot.exteriorHomeo.symm_apply_apply y
  rw [h]
  have h1 := Set.ext_iff.1 (Surgery.Unknot.exteriorHomeo_image_boundary 0)
    (Surgery.Unknot.exteriorHomeo y)
  rw [Surgery.Unknot.exteriorHomeo.injective.mem_set_image] at h1
  exact h1.symm

/-- The longitude is the parallel of the standard tube of the unknot. -/
theorem coe_longitude_exp (t : ℝ) :
    (longitude (Circle.exp t)).1 = (Knot.SphereTube.tube 0).parallel 0 0 t :=
  (Surgery.Unknot.tubeMap_zero_eq t 1).symm

/-- The standard tube of the unknot is zero-framed: its parallel, the longitude, has the linking
number zero with the unknot. -/
theorem isZeroFramed_tube : (Knot.SphereTube.tube 0).IsZeroFramed :=
  (Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl

/-- The longitude is the curve `∂D² × {1}` of the solid torus. -/
theorem homeomorphSolidTorus_longitude (u : Circle) :
    homeomorphSolidTorus (longitude u) =
      (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, 1) := by
  rw [homeomorphSolidTorus, Homeomorph.symm_apply_eq]
  exact Subtype.ext (Surgery.Unknot.cliffordInner_circle u 1).symm

/-- The longitude is contractible in the exterior. -/
theorem nullhomotopic_longitude : longitude.Nullhomotopic := by
  have hc : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  let f : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, by fun_prop⟩
  let g : C(closedBall (0 : ℂ) 1, (Knot.SphereTube.tube 0).exterior) :=
    ⟨fun z => homeomorphSolidTorus.symm (z, 1), by fun_prop⟩
  have h : longitude = (g.comp (ContinuousMap.id _)).comp f :=
    ContinuousMap.ext fun u =>
      (homeomorphSolidTorus.symm_apply_eq.2 (homeomorphSolidTorus_longitude u).symm).symm
  rw [h]
  exact ((id_nullhomotopic _).comp_right g).comp_left f

/-- The spanning disc is the disc `D² × {1}` of the solid torus. -/
theorem mem_spanningDisc_iff (x : (Knot.SphereTube.tube 0).exterior) :
    x ∈ spanningDisc ↔ (homeomorphSolidTorus x).2 = 1 := by
  obtain ⟨y, rfl⟩ := Surgery.Unknot.exteriorHomeo.surjective x
  have h : homeomorphSolidTorus (Surgery.Unknot.exteriorHomeo y) = y :=
    Surgery.Unknot.exteriorHomeo.symm_apply_apply y
  have h2 := congrArg Complex.re (coe_snd y)
  have h3 := congrArg Complex.im (coe_snd y)
  rw [Complex.re_ofReal_mul] at h2
  rw [Complex.im_ofReal_mul] at h3
  have hr := Complex.cliffordRadius_pos y.1
  have hn : (y.2 : ℂ).re ^ 2 + (y.2 : ℂ).im ^ 2 = 1 := by
    have h4 := Complex.sq_norm (y.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h4
    linarith
  rw [h]
  change (Surgery.Unknot.exteriorHomeo y).1.1 3 = 0 ∧ 0 ≤ (Surgery.Unknot.exteriorHomeo y).1.1 2 ↔ _
  rw [show (Surgery.Unknot.exteriorHomeo y).1.1 3 = _ from h3,
    show (Surgery.Unknot.exteriorHomeo y).1.1 2 = _ from h2, mul_eq_zero, or_iff_right hr.ne',
    mul_nonneg_iff_of_pos_left hr]
  refine ⟨fun h0 => Circle.ext (Complex.ext ?_ h0.1), fun h0 => ?_⟩
  · have h1 : (y.2 : ℂ).re ^ 2 = 1 := by
      rw [h0.1] at hn
      linarith
    exact (pow_eq_one_iff_of_nonneg h0.2 two_ne_zero).1 h1
  · rw [h0]
    simp

/-- The boundary of the spanning disc is the longitude. -/
theorem spanningDisc_inter_boundaryTorus :
    spanningDisc ∩ Subtype.val ⁻¹' (Knot.SphereTube.tube 0).boundaryTorus 0 =
      Set.range longitude := by
  ext x
  rw [Set.mem_inter_iff, mem_spanningDisc_iff, Set.mem_preimage, mem_boundaryTorus_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h2⟩, homeomorphSolidTorus.injective
      ((homeomorphSolidTorus_longitude _).trans (Prod.ext rfl h1.symm))⟩
  · rintro ⟨u, rfl⟩
    rw [homeomorphSolidTorus_longitude]
    exact ⟨rfl, Circle.norm_coe u⟩

end Published3.UnknotExterior
