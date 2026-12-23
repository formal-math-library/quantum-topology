import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RowSphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SlopePlace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.AxisShift
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponGraph

/-!
# The ball with a coupon as a state of the sphere of a row

A shift of rays is a positive diffeomorphism of the sphere that carries the places of the radial
coupon, read on the great circle of the row, onto the places of the row with their vectors. With
the boundary read through the quarter turn and a shift, the ball with a coupon and straight strands
is a decorated cobordism to the sphere of the row. Its class is pulled back from the sphere along
the radii, so off the centre it is that of the cylinder.

## Main definitions

* `Canon.SphereRow.IsRayShift`, `Canon.SphereRow.IsRayShift.couponBall`.

## Main results

* `Canon.SphereRow.exists_isRayShift`
-/

noncomputable section

open CategoryTheory Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

open SphereCurves (sphere₂ southPole)
open SpherePlane (axisPoint)
open RadialCollar (direction coe_direction)
open Skein (radialPlace leftSign)
open CouponBall (legRay legUnit)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CouponBall

/-- The coordinate on the great circle of the row of the ray of a place after the quarter turn. -/
def legAxis (n : ℕ) (j : Fin n) : ℝ := SpherePlane.slopePlace (radialPlace n j)

/-- The point of the sphere on the ray of a place. -/
def legPoint (n : ℕ) (j : Fin n) : UnitSphere 2 :=
  ⟨legUnit n j, mem_sphere_zero_iff_norm.2 (norm_legUnit j)⟩

variable {n : ℕ} (j : Fin n)

lemma norm_legRay : ‖legRay n j‖ = √(1 + radialPlace n j ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, add_comm]

lemma sq_legAxis : 1 + legAxis n j ^ 2 = 2 * ‖legRay n j‖ / (1 + ‖legRay n j‖) ∧
    1 - legAxis n j ^ 2 = 2 / (1 + ‖legRay n j‖) := by
  rw [norm_legRay]
  exact SpherePlane.sq_slopePlace _

lemma strictMono_legAxis (n : ℕ) : StrictMono (legAxis n) :=
  SpherePlane.strictMono_slopePlace.comp (Skein.strictMono_radialPlace n)

/-- The quarter turn carries the point of a ray to the great circle of the row. -/
lemma sphereUpturn_legPoint : sphereUpturn (legPoint n j) = axisPoint (legAxis n j) := by
  refine Subtype.ext ?_
  show spaceUpturn (legUnit n j) = SpherePlane.embedding !₂[legAxis n j, 0]
  obtain ⟨h1, h2⟩ := sq_legAxis j
  have hs := norm_legRay_pos j
  rw [spaceUpturn_apply, legUnit]
  ext i
  fin_cases i <;> simp [SpherePlane.embedding, h1, h2]
  · rw [legAxis, SpherePlane.slopePlace, ← norm_legRay]
    field_simp
  · field_simp

/-- The vector along the great circle at a point of it, in space. -/
lemma sphereIncl_axisVector (a : ℝ) :
    sphereIncl (axisPoint a)
        (differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[a, 0] (EuclideanSpace.single 0 1)) =
      !₂[(2 - 2 * a ^ 2) / (1 + a ^ 2) ^ 2, 0, -4 * a / (1 + a ^ 2) ^ 2] := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set w : E2 := !₂[a, 0] with hw
  have hc := mfderiv_comp w ((contMDiff_coe_sphere (m := ∞) (E := E3)
      (n := 2)).mdifferentiableAt (x := SpherePlane.point w) (by simp))
    (SpherePlane.contMDiff_point.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hc
  refine (DFunLike.congr_fun hc (EuclideanSpace.single 0 1)).symm.trans ?_
  have hd : HasDerivAt (fun s : ℝ => SpherePlane.embedding (w + s • EuclideanSpace.single 0 1))
      (((2 - 2 * a ^ 2) / (1 + a ^ 2) ^ 2) • (!₂[1, 0, 0] : E3) +
        ((-4 * a) / (1 + a ^ 2) ^ 2) • (!₂[0, 0, 1] : E3)) 0 := by
    have e : (fun s : ℝ => SpherePlane.embedding (w + s • EuclideanSpace.single 0 1)) =
        fun s => (2 * (a + s) / (1 + (a + s) ^ 2)) • (!₂[1, 0, 0] : E3) +
          ((1 - (a + s) ^ 2) / (1 + (a + s) ^ 2)) • (!₂[0, 0, 1] : E3) := funext fun s => by
      ext i
      fin_cases i <;> simp [SpherePlane.embedding, hw]
    have h1 : HasDerivAt (fun s : ℝ => a + s) 1 0 := (hasDerivAt_id' 0).const_add a
    have hne : 1 + (a + 0) ^ 2 ≠ 0 := by positivity
    rw [e]
    refine (((h1.const_mul 2).fun_div ((h1.fun_pow 2).const_add 1) hne).congr_deriv
      ?_).smul_const _ |>.fun_add ((((h1.fun_pow 2).const_sub 1).fun_div
        ((h1.fun_pow 2).const_add 1) hne).congr_deriv ?_ |>.smul_const _) <;>
      · simp; field_simp; ring
  refine (((SpherePlane.contDiff_embedding.differentiable (by simp) w).hasFDerivAt.hasLineDerivAt
    (EuclideanSpace.single 0 1)).unique hd).trans ?_
  ext i
  fin_cases i <;> simp

/-- The quarter turn in the tangent planes. -/
lemma sphereIncl_differential_sphereUpturn (y : UnitSphere 2) (v : E2) :
    sphereIncl (sphereUpturn y) (differential (𝓡 2) (𝓡 2) sphereUpturn y v) =
      spaceUpturn (sphereIncl y v) := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) :=
    contMDiff_coe_sphere
  have h1 := mfderiv_comp y ((hi _).mdifferentiableAt (by simp))
    ((sphereUpturn.contMDiff y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp y (g := fun z : E3 => spaceUpturn z)
    (spaceUpturn.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt)
    ((hi y).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, show fderiv ℝ (fun z : E3 => spaceUpturn z) (y : E3) =
    (spaceUpturn.toContinuousLinearEquiv : E3 →L[ℝ] E3) from
      spaceUpturn.toContinuousLinearEquiv.fderiv] at h2
  exact ((DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v) :)

/-- The quarter turn carries the horizontal tangent vector of a ray to a multiple of the vector
along the great circle. -/
lemma spaceUpturn_horizontal :
    (1 + ‖legRay n j‖) • spaceUpturn
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - legUnit n j 0 • legUnit n j) =
      sphereIncl (axisPoint (legAxis n j))
        (differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[legAxis n j, 0]
          (EuclideanSpace.single 0 1)) := by
  obtain ⟨h1, h2⟩ := sq_legAxis j
  have hs := norm_legRay_pos j
  have hx : radialPlace n j ^ 2 = ‖legRay n j‖ ^ 2 - 1 := by
    rw [norm_legRay, Real.sq_sqrt (by positivity)]; ring
  rw [sphereIncl_axisVector, spaceUpturn_apply, h1,
    show 2 - 2 * legAxis n j ^ 2 = 2 * (1 - legAxis n j ^ 2) by ring, h2]
  ext i
  fin_cases i <;> simp [legUnit]
  · field_simp
    linear_combination (-1 : ℝ) * hx
  · rw [legAxis, SpherePlane.slopePlace, ← norm_legRay]
    field_simp
    ring

lemma coe_direction_eq_legUnit {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : direction v = legPoint n j) : v = ‖v‖ • legUnit n j := by
  have h' : (direction v : E3) = legUnit n j := congrArg Subtype.val h
  rw [← h', coe_direction hv, smul_inv_smul₀ (norm_ne_zero_iff.2 hv)]

lemma direction_smul_legUnit {ρ : ℝ} (hρ : 0 < ρ) :
    direction (ρ • legUnit n j) = legPoint n j := by
  have h0 : legUnit n j ≠ 0 := fun e => by simpa [e] using norm_legUnit j
  refine Subtype.ext ?_
  rw [coe_direction (smul_ne_zero hρ.ne' h0), norm_smul, norm_legUnit, mul_one,
    Real.norm_of_nonneg hρ.le, inv_smul_smul₀ hρ.ne']
  rfl

/-- The height above the cut cylinder increases outwards. -/
lemma strictMonoOn_ballHeight : StrictMonoOn ballHeight (Ioi 0) :=
  fun a ha b _ hab => (strictMono_of_deriv_pos deriv_heightBend_pos)
    (by linarith [Real.log_lt_log ha hab])

end CouponBall

namespace SphereRow

open DecoratedSurface CouponBall

variable {r : ℕ} [r.AtLeastTwo] (R : SphereRow r)

/-- A positive diffeomorphism of the sphere that carries the places of the radial coupon on the
great circle onto those of the row, with their vectors. -/
structure IsRayShift (L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2) : Prop where
  positive : IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2) L
  point_eq : ∀ j, L (axisPoint (legAxis R.ends.length j)) = axisPoint (R.place j)
  vector_eq : ∀ j,
    differential (𝓡 2) (𝓡 2) L (axisPoint (legAxis R.ends.length j))
        (differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[legAxis R.ends.length j, 0]
          (EuclideanSpace.single 0 1)) =
      (R.point j).2

/-- Every row has a shift. -/
theorem exists_isRayShift : ∃ L, R.IsRayShift L :=
  let ⟨L, hL, h⟩ := SpherePlane.exists_diffeomorph_axisPoint
    (strictMono_legAxis R.ends.length) R.strictMono_place
  ⟨L, hL, fun j => (h j).1, fun j => (h j).2⟩

variable {R} {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2} (hL : R.IsRayShift L)
include hL

lemma IsRayShift.positive_trans :
    IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2)
      (sphereUpturn.trans L) :=
  hL.positive.comp isOrientationPreserving_sphereUpturn (L.mdifferentiable (by simp))
    (sphereUpturn.mdifferentiable (by simp))

lemma IsRayShift.turn_legPoint (j : Fin R.ends.length) :
    sphereUpturn.trans L (legPoint R.ends.length j) = (R.point j).proj :=
  (congrArg L (sphereUpturn_legPoint j)).trans (hL.point_eq j)

/-- The bordism of the ball turned by the quarter turn and the shift. -/
abbrev IsRayShift.bordism : Bordism (ClosedOrientedManifold.empty 2) sphere₂ :=
  turnedBall (sphereUpturn.trans L) hL.positive_trans

lemma IsRayShift.val_outFace (y : UnitSphere 2) :
    unitBallDomain.val (hL.bordism.outFace y) =
      ((sphereUpturn.trans L).symm y : EuclideanSpace ℝ (Fin 3)) := by
  refine (val_roundBall_collar_zero 0 one_pos _).trans ?_
  rw [zero_add, one_smul]

lemma IsRayShift.outFace_point (j : Fin R.ends.length) :
    unitBallDomain.val (hL.bordism.outFace (R.point j).proj) = legUnit R.ends.length j := by
  rw [hL.val_outFace, ← hL.turn_legPoint, Diffeomorph.symm_apply_apply]
  rfl

/-- The turn carries the horizontal tangent vector of a ray to that of the point of the row. -/
lemma IsRayShift.exists_horizontal (j : Fin R.ends.length) :
    ∃ w, sphereIncl (legPoint R.ends.length j) w = (1 + ‖legRay R.ends.length j‖) •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
          legUnit R.ends.length j 0 • legUnit R.ends.length j) ∧
      differential (𝓡 2) (𝓡 2) (sphereUpturn.trans L) (legPoint R.ends.length j) w =
        (R.point j).2 := by
  set p := legPoint R.ends.length j
  obtain ⟨w, hw⟩ :=
    ((sphereUpturn.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).surjective
      (differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[legAxis R.ends.length j, 0]
        (EuclideanSpace.single 0 1))
  change differential (𝓡 2) (𝓡 2) sphereUpturn p w = _ at hw
  refine ⟨w, spaceUpturn.injective ((sphereIncl_differential_sphereUpturn p w).symm.trans
    ((congrArg (sphereIncl (sphereUpturn p)) hw).trans ?_)), ?_⟩
  · rw [sphereUpturn_legPoint, map_smul, spaceUpturn_horizontal]
  · have h := mfderiv_comp p ((L.contMDiff (sphereUpturn p)).mdifferentiableAt (by simp))
      ((sphereUpturn.contMDiff p).mdifferentiableAt (by simp))
    refine (DFunLike.congr_fun h w).trans ?_
    show differential (𝓡 2) (𝓡 2) L (sphereUpturn p)
      (differential (𝓡 2) (𝓡 2) sphereUpturn p w) = _
    rw [hw, sphereUpturn_legPoint]
    exact hL.vector_eq j

/-- The vector of a point of the row at the boundary of the ball, in space. -/
lemma IsRayShift.differential_val_outFace_point (j : Fin R.ends.length) :
    differential (collarModel 2) (𝓡 3) unitBallDomain.val
        (hL.bordism.outFace (R.point j).proj)
        (differential (𝓡 2) (collarModel 2) hL.bordism.outFace (R.point j).proj (R.point j).2) =
      (1 + ‖legRay R.ends.length j‖) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
        legUnit R.ends.length j 0 • legUnit R.ends.length j) := by
  set Ω := sphereUpturn.trans L
  set p := legPoint R.ends.length j
  obtain ⟨w, hwi, hΩ⟩ := hL.exists_horizontal j
  have hinv : differential (𝓡 2) (𝓡 2) Ω.symm (R.point j).proj (R.point j).2 = w := by
    have h := mfderiv_comp p ((Ω.symm.contMDiff (Ω p)).mdifferentiableAt (by simp))
      ((Ω.contMDiff p).mdifferentiableAt (by simp))
    rw [show Ω.symm ∘ Ω = id from funext Ω.symm_apply_apply, mfderiv_id] at h
    rw [← hΩ, ← hL.turn_legPoint j]
    exact (DFunLike.congr_fun h w).symm
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) :=
    contMDiff_coe_sphere
  have h1 := mfderiv_comp (R.point j).proj
    ((unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp))
    (hL.bordism.contMDiff_outFace.mdifferentiableAt (x := (R.point j).proj) (by simp))
  have h2 := mfderiv_comp (R.point j).proj ((hi _).mdifferentiableAt (by simp))
    ((Ω.symm.contMDiff (R.point j).proj).mdifferentiableAt (by simp))
  rw [show unitBallDomain.val ∘ hL.bordism.outFace = Subtype.val ∘ Ω.symm from
    funext hL.val_outFace] at h1
  refine (DFunLike.congr_fun h1 _).symm.trans ((DFunLike.congr_fun h2 _).trans ?_)
  show sphereIncl (Ω.symm (R.point j).proj)
    (differential (𝓡 2) (𝓡 2) Ω.symm (R.point j).proj (R.point j).2) = _
  refine (congrArg (sphereIncl _) hinv).trans ?_
  rw [← hL.turn_legPoint j, Diffeomorph.symm_apply_apply]
  exact hwi

variable (g : CouponColour (UnrolledWeightModule r) [] R.ends)

/-- Off the graph the radius through the shift meets no point of the row. -/
lemma IsRayShift.turn_direction_notMem {z : unitBallDomain.Space}
    (hz : z ∈ (CouponBall.graph g).imageᶜ) :
    sphereUpturn.trans L (direction (unitBallDomain.val z)) ∈ R.sphere.pointsᶜ := by
  rintro ⟨j, hj⟩
  have h0 : unitBallDomain.val z ≠ 0 := fun h => hz (center_mem_image g h)
  exact hz (mem_image_graph_of_direction g j (coe_direction_eq_legUnit j h0
    ((sphereUpturn.trans L).injective (hj.symm.trans (hL.turn_legPoint j).symm))))

/-- The projection along the radii onto the sphere of the row. -/
def IsRayShift.projection : C(↥(CouponBall.graph g).imageᶜ, R.sphere.Punctured) :=
  ⟨fun z => ⟨sphereUpturn.trans L (direction (unitBallDomain.val z.1)),
      hL.turn_direction_notMem g z.2⟩,
    ((sphereUpturn.trans L).continuous.comp
      (RadialCollar.contMDiffOn_direction.continuousOn.comp_continuous
        (unitBallDomain.continuous_val.comp continuous_subtype_val)
        fun z h => absurd (center_mem_image g h) z.2)).subtype_mk _⟩

lemma IsRayShift.projection_outFace {z : ↥(CouponBall.graph g).imageᶜ} {y : UnitSphere 2}
    (h : z.1 = hL.bordism.outFace y) : ((hL.projection g z).1 : UnitSphere 2) = y := by
  show sphereUpturn.trans L (direction (unitBallDomain.val z.1)) = y
  rw [h, hL.val_outFace, show direction
    ((sphereUpturn.trans L).symm y : EuclideanSpace ℝ (Fin 3)) = (sphereUpturn.trans L).symm y from
      Subtype.ext (by rw [coe_direction (ne_zero_of_mem_unit_sphere _), norm_eq_of_mem_sphere,
        inv_one, one_smul]), Diffeomorph.apply_symm_apply]

lemma IsRayShift.mapsTo_projection : MapsTo (hL.projection g)
    (Subtype.val ⁻¹' (hL.bordism.inFace '' range (DecoratedSurface.empty r).basePoint ∪
      hL.bordism.outFace '' range R.sphere.basePoint)) R.sphere.baseSet := by
  rintro z (⟨x, -, -⟩ | ⟨y, hy, e⟩)
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
  · show ((hL.projection g z).1 : UnitSphere 2) ∈ range R.sphere.basePoint
    rwa [hL.projection_outFace g e.symm]

/-- A meridian of a strand goes to one of its vertical segment in the cylinder. -/
lemma IsRayShift.exists_meridian (i : Fin R.ends.length)
    (γ : C(Circle, ↥(CouponBall.graph g).imageᶜ))
    (hγ : IsMeridianLoop unitBallDomain.orientation (CouponBall.graph g).image
      ((CouponBall.graph g).curve (Sum.inr i)) (Icc 0 1) γ) :
    ∃ γ' : C(Circle, R.sphere.Punctured),
      IsPointMeridian R.sphere.surface R.sphere.points (R.point i).proj γ' ∧
      loopHomologyClass ((hL.projection g).comp γ) =
        (if !(R.ends.get i).2 then (-1 : ℤ) else 1) • loopHomologyClass γ' := by
  set Ω := sphereUpturn.trans L
  obtain ⟨φ, hφ, hinj, hor, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hρ : ∀ z : ℝ, 0 < edgeRadius R.ends i (s z) := fun z =>
    (portRadius_pos i).trans_le (edgeRadius_mem i (hsa z).1).1
  have hval : ∀ z : ℝ, unitBallDomain.val (φ !₂[0, 0, z]) =
      edgeRadius R.ends i (s z) • legUnit R.ends.length i := fun z => by
    rw [(hsa z).2]
    exact val_legBand i (hsa z).1
  have hline : ∀ x, φ x ∈ (CouponBall.graph g).image → φ x = φ !₂[0, 0, x 2] := fun x hx => by
    obtain ⟨h0, h1⟩ := (hK x).1 hx
    congr 1
    ext k
    fin_cases k <;> simp [h0, h1]
  have hne : ∀ x, unitBallDomain.val (φ x) ≠ 0 := fun x h0 => by
    have h1 := (congrArg unitBallDomain.val (hline x (center_mem_image g h0))).symm.trans h0
    rw [hval, smul_eq_zero] at h1
    exact h1.elim (hρ _).ne' fun h => by simpa [h] using norm_legUnit i
  set ψ := ballToCylinder Ω ∘ φ
  have hψ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ ψ x := fun x =>
    (hφ x).comp (K := collarModel 2) _ (isLocalDiffeomorphAt_ballToCylinder Ω (hne x))
  have hψor : IsOrientationPreserving (standardOrientation 3)
      R.sphere.surface.cylinderOrientation ψ := fun x =>
    PreservesOrientationAt.comp (preservesOrientationAt_ballToCylinder Ω hL.positive_trans (hne x))
      (hor x) ((isLocalDiffeomorphAt_ballToCylinder Ω (hne x)).mdifferentiableAt (by simp))
      ((hφ x).mdifferentiableAt (by simp))
  have hψK : ∀ x, ψ x ∈ R.sphere.verticalGraph.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    refine R.sphere.mem_image_verticalGraph.trans (Iff.trans ?_ (hK x))
    refine ⟨fun h => by_contra fun hx => hL.turn_direction_notMem g hx h, fun hx => ?_⟩
    rw [show ψ x = ballToCylinder Ω (φ !₂[0, 0, x 2]) from
      congrArg (ballToCylinder Ω) (hline x hx)]
    show Ω (direction _) ∈ R.sphere.points
    rw [hval, direction_smul_legUnit i (hρ _), hL.turn_legPoint]
    exact ⟨i, rfl⟩
  set h := fun z : ℝ => ballHeight (edgeRadius R.ends i (s z))
  have hh : ∀ z, h z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨(ballHeight_pos _).le, ballHeight_le_one (hρ z).le (edgeRadius_mem i (hsa z).1).2⟩
  have hhc : Continuous h := contDiff_heightBend.continuous.comp (continuous_const.add
    (continuous_const.mul (((contDiff_edgeRadius i).continuous.comp hsc).log fun z => (hρ z).ne')))
  set s' := fun z : ℝ => if !(R.ends.get i).2 then 1 - h z else h z
  have hcurve : ∀ z, ψ !₂[0, 0, z] =
      ((R.point i).proj, segmentHeight (!(R.ends.get i).2) (s' z)) := fun z => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show Ω (direction _) = _
      rw [hval, direction_smul_legUnit i (hρ _), hL.turn_legPoint]
    · rw [coe_segmentHeight _ (by
        cases hb : (R.ends.get i).2 <;> simp [s', hb, -List.get_eq_getElem] <;> constructor <;>
          linarith [(hh z).1, (hh z).2])]
      show ((ballToCylinder Ω (φ !₂[0, 0, z])).2 : ℝ) = _
      rw [coe_snd_ballToCylinder, hval, norm_smul, norm_legUnit, mul_one,
        Real.norm_of_nonneg (hρ z).le]
      cases hb : (R.ends.get i).2 <;> simp [s', h, hb, -List.get_eq_getElem]
  let γ₂ : C(Circle, ↥R.sphere.verticalGraph.imageᶜ) :=
    ⟨fun w => ⟨ballToCylinder Ω (γ w).1, fun hm =>
        hL.turn_direction_notMem g (γ w).2 (R.sphere.mem_image_verticalGraph.1 hm)⟩,
      ((continuousOn_ballToCylinder Ω).comp_continuous
        (continuous_subtype_val.comp γ.continuous)
          fun w h0 => (γ w).2 (center_mem_image g h0)).subtype_mk _⟩
  have hγ₂ : IsMeridianLoop R.sphere.surface.cylinderOrientation R.sphere.verticalGraph.image
      (fun t => ((R.point i).proj, segmentHeight (!(R.ends.get i).2) t)) (Icc 0 1) γ₂ := by
    refine ⟨ψ, hψ, fun x y e => hinj (injOn_ballToCylinder Ω (hne x) (hne y) e), hψor, hψK,
      ⟨s', ?_, ?_, fun z => ⟨?_, hcurve z⟩⟩, fun w => congrArg (ballToCylinder Ω) (hw w)⟩
    · intro a b hab
      have := hs hab
      have hp := sub_pos.2 (portRadius_lt_one i)
      cases hb : (R.ends.get i).2 <;> simp only [s', h, hb, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, if_true, if_false]
      · refine sub_lt_sub_left (strictMonoOn_ballHeight (hρ _) (hρ _) ?_) _
        simp only [edgeRadius, hb, Bool.false_eq_true, if_false]
        nlinarith
      · refine strictMonoOn_ballHeight (hρ _) (hρ _) ?_
        simp only [edgeRadius, hb, if_true]
        nlinarith
    · cases hb : (R.ends.get i).2 <;> simp [s', hb, -List.get_eq_getElem] <;> fun_prop
    · cases hb : (R.ends.get i).2 <;> simp [s', hb, -List.get_eq_getElem] <;> constructor <;>
        linarith [(hh z).1, (hh z).2]
  exact IsMeridianLoop.exists_isPointMeridian (P := R.sphere.points)
    (fun _ => R.sphere.mem_image_verticalGraph) (fun _ _ => rfl) hγ₂ R.sphere.tubeProjection
    fun _ => rfl

/-- A strand ends as a marked end. -/
lemma IsRayShift.isMarkedEnd (j : Fin R.ends.length) (b : Fin 2)
    (hb : decide (b = 0) = !(R.ends.get j).2) :
    IsMarkedEnd (CouponBall.graph g) hL.bordism.outFace (R.point j) (!(R.ends.get j).2)
      (R.ends.get j).1 j b := by
  have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ b.isLt⟩
  have hρ : edgeRadius R.ends j ((b : ℕ) : ℝ) = 1 := by
    unfold edgeRadius
    fin_cases b <;> cases hu : (R.ends.get j).2 <;> simp_all
  have hproj : (legBand R.ends j ((b : ℕ) : ℝ)).proj = hL.bordism.outFace (R.point j).proj :=
    unitBallDomain.val_injective (by rw [val_legBand j hbI, hρ, one_smul, hL.outFace_point])
  have hav := hL.differential_val_outFace_point j
  refine ⟨rfl, hproj, ?_, 1, one_pos, ?_⟩
  · rintro ⟨v, hv⟩
    have h1 := differential_val_velocity j hbI
    rw [show mfderivWithin 𝓘(ℝ) (collarModel 2) (fun u => (legBand R.ends j u).proj) (Icc 0 1)
      ((b : ℕ) : ℝ) (1 : ℝ) = _ from hv.symm, hproj] at h1
    have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) := contMDiff_coe_sphere
    have h2 := mfderiv_comp (R.point j).proj
      ((unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp))
      (hL.bordism.contMDiff_outFace.mdifferentiableAt (x := (R.point j).proj) (by simp))
    have h3 := mfderiv_comp (R.point j).proj ((hi _).mdifferentiableAt (by simp))
      (((sphereUpturn.trans L).symm.contMDiff (R.point j).proj).mdifferentiableAt (by simp))
    rw [show unitBallDomain.val ∘ hL.bordism.outFace =
      Subtype.val ∘ (sphereUpturn.trans L).symm from
      funext hL.val_outFace] at h2
    have h4 := ((DFunLike.congr_fun h3 v).symm.trans (DFunLike.congr_fun h2 v)).trans h1
    set y := (sphereUpturn.trans L).symm (R.point j).proj with hy
    set w := differential (𝓡 2) (𝓡 2) (sphereUpturn.trans L).symm (R.point j).proj v
    have hm : sphereIncl y w ∈ (ℝ ∙ (y : E3))ᗮ :=
      (range_mvfderiv_subtypeVal (n := 2) y).le (LinearMap.mem_range_self _ w)
    have hye : (y : E3) = legUnit R.ends.length j := by
      rw [hy, ← hL.turn_legPoint j, Diffeomorph.symm_apply_apply]
      rfl
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hye,
      show sphereIncl y w = _ from h4, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_legUnit] at hm
    have := sub_pos.2 (portRadius_lt_one j)
    cases hu : (R.ends.get j).2 <;> simp [hu, -List.get_eq_getElem] at hm <;> linarith
  · refine (unitBallDomain.bijective_differential_val (legBand R.ends j ((b : ℕ) : ℝ)).proj).1 ?_
    refine (differential_val_legBand j hbI).trans ?_
    erw [map_smul, map_smul, map_smul, hproj, hav, hρ,
      bandField_eq_of_le _ _ (by rw [Real.log_one]; norm_num)]
    cases hu : (R.ends.get j).2 <;>
      simp [leftSign, smul_smul]

variable (hP : ∃ e ∈ R.ends, Projective e.1)
include hP

/-- The ball with the coupon as a state of the sphere of the row. -/
@[reducible]
def IsRayShift.couponBall : DecoratedCobordism (DecoratedSurface.empty r) R.sphere where
  bordism := hL.bordism
  weight := 0
  graph := CouponBall.graph g
  endEquiv := (Equiv.emptySum (Fin 0) _).symm
  isMarkedEnd i b e h := by
    obtain ⟨rfl, hu⟩ : i = e ∧ decide (b = 0) ≠ (R.ends.get i).2 := by
      revert h
      by_cases hd : decide (b = 0) = (R.ends.get i).2 <;> simp [hd, -List.get_eq_getElem]
    have hb : decide (b = 0) = !(R.ends.get i).2 := by
      revert hu
      cases decide (b = 0) <;> cases (R.ends.get i).2 <;> simp
    exact ⟨hL.isMarkedEnd g i b hb, hb⟩
  image_inter_boundary := by
    ext z
    constructor
    · rintro ⟨hz, hbd⟩
      rw [hL.bordism.boundary_eq] at hbd
      rcases hbd with ⟨⟨x, a⟩, -, -⟩ | ⟨⟨y, a⟩, ha, rfl⟩
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
      obtain rfl : a = 0 := ha
      have hn : ‖unitBallDomain.val (hL.bordism.outFace y)‖ = 1 := by
        rw [hL.val_outFace, norm_eq_of_mem_sphere]
      refine Or.inr ⟨y, ?_, rfl⟩
      rcases (CouponBall.mem_image_graph g).1 hz with ⟨q, -, hq⟩ | ⟨i, ρ, hρ, hv⟩
      · rw [show hL.bordism.outFace y = _ from hq.symm, val_couponSquare] at hn
        exact absurd hn (norm_ballPoint_lt _).ne
      · change unitBallDomain.val (hL.bordism.outFace y) = _ at hv
        have h1 : ρ = 1 := by
          rwa [hv, norm_smul, norm_legUnit, mul_one,
            Real.norm_of_nonneg ((portRadius_pos i).le.trans hρ.1)] at hn
        rw [h1, one_smul, hL.val_outFace] at hv
        refine ⟨i, ((hL.turn_legPoint i).symm.trans ?_)⟩
        rw [← show (sphereUpturn.trans L).symm y = legPoint R.ends.length i from Subtype.ext hv,
          Diffeomorph.apply_symm_apply]
    · rintro (⟨x, -, -⟩ | ⟨y, ⟨i, rfl⟩, rfl⟩)
      · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
      refine ⟨(CouponBall.mem_image_graph g).2 (Or.inr ⟨i, 1,
        ⟨(portRadius_lt_one i).le, le_rfl⟩, ?_⟩), hL.bordism.outFace_mem_boundary _⟩
      rw [one_smul]
      exact hL.outFace_point i
  omega := RelativeCohomologyOne.map (hL.projection g) (hL.mapsTo_projection g) R.sphere.omega
  omega_inFace f h _ :=
    have : IsEmpty (DecoratedSurface.empty r).Punctured :=
      ⟨fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x.1⟩
    (RelativeCohomologyOne.eq_zero_of_isEmpty _).trans
      (RelativeCohomologyOne.eq_zero_of_isEmpty _).symm
  omega_outFace f h hf :=
    ((RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_congr
      (g := ContinuousMap.id R.sphere.Punctured)
      (ContinuousMap.ext fun x => Subtype.ext (hL.projection_outFace g (hf x))) _ (mapsTo_id _)
      _)).trans (RelativeCohomologyOne.map_id _)
  omega_meridian e γ hγ := by
    rcases e with e | i
    · exact e.elim0
    obtain ⟨γ', hγ', hcl⟩ := hL.exists_meridian g i γ hγ
    have h1 := ((RelativeCohomologyOne.toHomologyHom_map (hL.projection g)
      (hL.mapsTo_projection g) R.sphere.omega (loopHomologyClass γ)).trans (congrArg _
        ((singularHomologyMap_loopHomologyClass (hL.projection g) γ).trans hcl))).trans
          (map_zsmul (RelativeCohomologyOne.toHomologyHom R.sphere.omega) _ _)
    exact (congrArg (UnrolledWeightModule.weightDegree · (R.ends.get i).1) h1).mpr
      (R.sphere.omega_meridian i γ' hγ')
  admissible x _ := by
    obtain ⟨e, he, hproj⟩ := hP
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    refine Or.inl ⟨Sum.inr i, hproj, ?_⟩
    have : PreconnectedSpace unitBallDomain.Space :=
      Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial

end SphereRow

end Canon

end
