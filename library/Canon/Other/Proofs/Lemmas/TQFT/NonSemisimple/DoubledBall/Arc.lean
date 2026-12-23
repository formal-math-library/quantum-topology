import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.DoubledArc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnitBall

/-!
# The orthogonal arc seen in the three-sphere

After a half turn about the vertical axis, inverse stereographic projection takes the orthogonal
arc into the circle `x₁ = 0`, `x₂ = 3/5`. On that circle the field towards the centre is a linear
function of the point, and so is the direction of the circle; both are respected by the exchange
of the two hemispheres, the direction up to sign. A rescaled band of the arc and the band of the
round circle both map to that field.

## Main definitions

* `Canon.DoubledBall.centring`, `Canon.DoubledBall.circleMap`: the field and the equation;
* `Canon.DoubledBall.bandScale`: the factor of the band of the arc.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.DoubledBall

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The half turn about the vertical axis. -/
def halfTurn : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[-v 0, -v 1, v 2]
      map_add' := fun v w ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v ↦ by ext i; fin_cases i <;> simp }

theorem halfTurn_apply (v : E3) : halfTurn v = !₂[-v 0, -v 1, v 2] := rfl

theorem halfTurn_halfTurn (v : E3) : halfTurn (halfTurn v) = v := by
  ext i; fin_cases i <;> simp [halfTurn_apply]

theorem sqLength_halfTurn (v : E3) : sqLength (halfTurn v) = sqLength v := by
  simp [sqLength, halfTurn_apply]

/-- The point of the sphere over a point of space. -/
def spherePoint (v : E3) : E4 := (toSphereThree v).1

theorem spherePoint_eq (v : E3) : spherePoint v =
    !₂[2 * v 0 / (sqLength v + 1), 2 * v 1 / (sqLength v + 1),
      2 * v 2 / (sqLength v + 1),
      (sqLength v - 1) / (sqLength v + 1)] := by
  ext i
  fin_cases i <;> simp [spherePoint, toSphereThree, SphereThree.mk']

/-- The differential of inverse stereographic projection at `v`, on `w`. -/
def pushVector (v w : E3) : E4 :=
  (2 / (sqLength v + 1)) • !₂[w 0, w 1, w 2, 0] -
    (4 * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) / (sqLength v + 1) ^ 2) •
      !₂[v 0, v 1, v 2, -1]

theorem hasDerivAt_spherePoint {γ : ℝ → E3} {w : E3} {t : ℝ} (h : HasDerivAt γ w t) :
    HasDerivAt (fun u ↦ spherePoint (γ u)) (pushVector (γ t) w) t := by
  have hc : ∀ i : Fin 3, HasDerivAt (fun u ↦ γ u i) (w i) t := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  have hs : HasDerivAt (fun u ↦ sqLength (γ u))
      (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2)) t := by
    refine ((((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).fun_add
      ((hc 2).fun_pow 2)).congr_deriv ?_
    push_cast
    ring
  have hN := (sqLength_add_one_pos (γ t)).ne'
  simp only [spherePoint_eq]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_pi (φ' := ![(2 * w 0 * (sqLength (γ t) + 1) - 2 * γ t 0 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        (2 * w 1 * (sqLength (γ t) + 1) - 2 * γ t 1 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        (2 * w 2 * (sqLength (γ t) + 1) - 2 * γ t 2 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        4 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2) / (sqLength (γ t) + 1) ^ 2])).2
      fun i : Fin 4 ↦ ?_) |>.congr_deriv ?_
  · exact (show HasDerivAt _ (![(2 * w 0 * (sqLength (γ t) + 1) - 2 * γ t 0 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        (2 * w 1 * (sqLength (γ t) + 1) - 2 * γ t 1 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        (2 * w 2 * (sqLength (γ t) + 1) - 2 * γ t 2 *
          (2 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2))) / (sqLength (γ t) + 1) ^ 2,
        4 * (γ t 0 * w 0 + γ t 1 * w 1 + γ t 2 * w 2) / (sqLength (γ t) + 1) ^ 2] i)
        t by
      fin_cases i
      exacts [((hc 0).const_mul 2).fun_div (hs.add_const 1) hN,
        ((hc 1).const_mul 2).fun_div (hs.add_const 1) hN,
        ((hc 2).const_mul 2).fun_div (hs.add_const 1) hN,
        ((hs.sub_const 1).fun_div (hs.add_const 1) hN).congr_deriv (by simp; ring)])
  · ext i
    fin_cases i <;> simp [pushVector] <;> field_simp <;> ring

theorem fderiv_spherePoint (v w : E3) : fderiv ℝ spherePoint v w = pushVector v w := by
  have h : HasDerivAt (fun u : ℝ ↦ v + u • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
  have := hasDerivAt_spherePoint h
  simp only [zero_smul, add_zero] at this
  exact ((contDiff_coe_toSphereThree.differentiable (by simp) v).hasFDerivAt.hasLineDerivAt
    w).unique this

/-- The exchange of the hemispheres. -/
def flip (p : E4) : E4 := !₂[p 0, p 1, p 2, -p 3]

/-- On the circle, the unit vector towards its centre. -/
def centring (p : E4) : E4 := !₂[-(3 / 4) * p 0, 0, 4 / 5, -(3 / 4) * p 3]

/-- On the circle, a vector along it. -/
def heading (p : E4) : E4 := !₂[p 3, 0, 0, -p 0]

theorem centring_flip (p : E4) : centring (flip p) = flip (centring p) := by
  ext i; fin_cases i <;> simp [centring, flip]

theorem heading_flip (p : E4) : heading (flip p) = -flip (heading p) := by
  ext i; fin_cases i <;> simp [heading, flip]

/-- The equation of the circle. -/
def circleMap (p : E4) : ℂ := ⟨5 / 3 * p 2 - 1, -p 1⟩

theorem circleMap_flip (p : E4) : circleMap (flip p) = circleMap p := by
  simp [circleMap, flip]

theorem circleMap_eq_zero_iff {p : E4} : circleMap p = 0 ↔ p 1 = 0 ∧ p 2 = 3 / 5 := by
  simp only [circleMap, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- The equation restricts to that of the arc, up to a positive factor. -/
theorem circleMap_spherePoint (v : E3) : circleMap (spherePoint (halfTurn v)) =
    ((2 / (sqLength v + 1) : ℝ) : ℂ) * BallArc.circleFunction v := by
  have hN := (sqLength_add_one_pos v).ne'
  rw [spherePoint_eq, sqLength_halfTurn]
  apply Complex.ext <;>
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
    simp [circleMap, BallArc.circleFunction, halfTurn_apply] <;> field_simp
  · simp [sqLength] at hN ⊢
    ring

/-- The factor of the band of the arc. -/
def bandScale (t : ℝ) : ℝ := 3 * (sqLength (BallArc.point t) + 1) / 8

theorem bandScale_pos (t : ℝ) : 0 < bandScale t :=
  div_pos (mul_pos three_pos (sqLength_add_one_pos _)) (by norm_num)

theorem contDiff_bandScale : ContDiff ℝ ∞ bandScale := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun t ↦ BallArc.point t i :=
    contDiff_euclidean.1 BallArc.contDiff_point
  have := h 0
  have := h 1
  have := h 2
  unfold bandScale sqLength
  fun_prop

theorem five_sub_cos_pos (t : ℝ) : 0 < 5 - 4 * cos (BallArc.angle t) := by
  linarith [cos_le_one (BallArc.angle t)]

theorem sqLength_point (t : ℝ) : sqLength (BallArc.point t) + 1 =
    10 / 9 * (5 - 4 * cos (BallArc.angle t)) := by
  have := BallArc.norm_point_sq t
  have h1 : BallArc.point t 1 = 0 := by simp [BallArc.point]
  simp only [sqLength, h1]
  linear_combination this

/-- The band of the arc maps to the field towards the centre. -/
theorem pushVector_band (t : ℝ) :
    pushVector (halfTurn (BallArc.point t)) (halfTurn (bandScale t • BallArc.normal t)) =
      centring (spherePoint (halfTurn (BallArc.point t))) := by
  have hd := five_sub_cos_pos t
  have hsq := sin_sq_add_cos_sq (BallArc.angle t)
  rw [spherePoint_eq, pushVector, sqLength_halfTurn, bandScale]
  simp only [sqLength_point, show sqLength (BallArc.point t) - 1 =
    10 / 9 * (5 - 4 * cos (BallArc.angle t)) - 2 by linarith [sqLength_point t]]
  ext i
  fin_cases i <;>
    simp [centring, halfTurn_apply, BallArc.point, BallArc.normal] <;> field_simp <;> grind

/-- The velocity of the arc maps to a positive multiple of the direction of the circle. -/
theorem pushVector_tangent (t : ℝ) :
    pushVector (halfTurn (BallArc.point t)) (halfTurn (BallArc.tangent t)) =
      (6 * BallArc.halfAngle / (5 - 4 * cos (BallArc.angle t))) •
        heading (spherePoint (halfTurn (BallArc.point t))) := by
  have hd := five_sub_cos_pos t
  have hsq := sin_sq_add_cos_sq (BallArc.angle t)
  rw [spherePoint_eq, pushVector, sqLength_halfTurn]
  simp only [sqLength_point, show sqLength (BallArc.point t) - 1 =
    10 / 9 * (5 - 4 * cos (BallArc.angle t)) - 2 by linarith [sqLength_point t]]
  ext i
  fin_cases i <;>
    simp [heading, halfTurn_apply, BallArc.point, BallArc.tangent] <;> field_simp <;> grind

/-- The round circle in the sphere. -/
theorem spherePoint_curve (t : ℝ) : spherePoint (DoubledArc.curve t) =
    !₂[-(4 / 5) * cos (2 * π * t), 0, 3 / 5, 4 / 5 * sin (2 * π * t)] := by
  have hd := DoubledArc.den_pos t
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  have hN : sqLength (DoubledArc.curve t) + 1 = 10 / DoubledArc.den t := by
    simp [sqLength, DoubledArc.curve]
    field_simp
    unfold DoubledArc.den
    linear_combination 16 * hsq
  rw [spherePoint_eq]
  simp only [hN, show sqLength (DoubledArc.curve t) - 1 =
    10 / DoubledArc.den t - 2 by linarith]
  ext i
  fin_cases i <;> simp [DoubledArc.curve] <;> field_simp <;>
    (try unfold DoubledArc.den) <;> ring

/-- The framing of the round circle maps to the field towards the centre, and its velocity to a
positive multiple of the direction. -/
theorem pushVector_curve (t : ℝ) :
    pushVector (DoubledArc.curve t) (DoubledArc.frame t) =
        centring (spherePoint (DoubledArc.curve t)) ∧
      pushVector (DoubledArc.curve t) (DoubledArc.velocity t) =
        (2 * π) • heading (spherePoint (DoubledArc.curve t)) := by
  have hd := DoubledArc.den_pos t
  have hπ := pi_pos
  have hsq := sin_sq_add_cos_sq (2 * π * t)
  have hv : HasDerivAt (fun u ↦ spherePoint (DoubledArc.curve u))
      ((2 * π) • heading (spherePoint (DoubledArc.curve t))) t := by
    simp only [spherePoint_curve]
    have ha : HasDerivAt (fun u ↦ 2 * π * u) (2 * π) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * π)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_pi (φ' := ![-(4 / 5) * (-sin (2 * π * t) * (2 * π)), 0, 0,
        4 / 5 * (cos (2 * π * t) * (2 * π))])).2 fun i : Fin 4 ↦ ?_) |>.congr_deriv ?_
    · exact (show HasDerivAt _ (![-(4 / 5) * (-sin (2 * π * t) * (2 * π)), 0, 0,
          4 / 5 * (cos (2 * π * t) * (2 * π))] i) t by
        fin_cases i
        exacts [ha.cos.const_mul _, hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (3 / 5 : ℝ),
          ha.sin.const_mul _])
    · ext i
      fin_cases i <;> simp [heading] <;> ring
  refine ⟨?_, (hasDerivAt_spherePoint (DoubledArc.hasDerivAt_curve t)).unique hv⟩
  have hN : sqLength (DoubledArc.curve t) + 1 = 10 / DoubledArc.den t := by
    simp [sqLength, DoubledArc.curve]
    field_simp
    unfold DoubledArc.den
    linear_combination 16 * hsq
  rw [spherePoint_curve, pushVector, hN]
  ext i
  fin_cases i <;>
    simp [centring, DoubledArc.frame, planeFraming, DoubledArc.velocity, DoubledArc.curve] <;>
    field_simp <;> (try unfold DoubledArc.den) <;> grind

/-- Every point of the circle is one of the round circle. -/
theorem exists_spherePoint_curve {p : E4} (hp : ‖p‖ = 1) (h : circleMap p = 0) :
    ∃ t, spherePoint (DoubledArc.curve t) = p := by
  obtain ⟨h1, h2⟩ := circleMap_eq_zero_iff.1 h
  set z : ℂ := ⟨-(5 / 4) * p 0, 5 / 4 * p 3⟩
  have hz : ‖z‖ = 1 := by
    have := EuclideanSpace.norm_sq_eq p
    simp [Fin.sum_univ_four, hp, h1, h2] at this
    rw [← pow_left_inj₀ (norm_nonneg z) zero_le_one two_ne_zero, Complex.sq_norm,
      Complex.normSq_mk]
    linear_combination (-25 / 16) * this
  have hz0 : z ≠ 0 := fun e ↦ by simp [e] at hz
  refine ⟨Complex.arg z / (2 * π), ?_⟩
  rw [spherePoint_curve, show 2 * π * (Complex.arg z / (2 * π)) = Complex.arg z by field_simp,
    Complex.cos_arg hz0, Complex.sin_arg, hz]
  ext i
  fin_cases i <;> simp [z, h1, h2] <;> ring

end Canon.DoubledBall

end
