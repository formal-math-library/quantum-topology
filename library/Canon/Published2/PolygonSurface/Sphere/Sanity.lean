import Canon.Published2.PolygonSurface.Sphere
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Tests for `Published2.PolygonSurface.sphereHomeomorph`

* The values on the open disc and on the boundary circle, with two examples.
* A rotation of the disc goes to the same rotation of the plane.
* The unit sphere of `ℝ³` is homeomorphic to the closed surface of genus `0`.
-/

namespace Published2.PolygonSurface.SphereSanity

/-- A point `x` of the open disc goes to the point `x / √(1 - |x|²)` of the plane. -/
theorem apply_mk_of_norm_lt_one (x : Canon.Skein.Disc) (hx : ‖(x : ℂ)‖ < 1) :
    sphereHomeomorph (Quotient.mk _ x) = ((x / √(1 - ‖(x : ℂ)‖ ^ 2) : ℂ) : OnePoint ℂ) := by
  have e : (x / √(1 - ‖(x : ℂ)‖ ^ 2) : ℂ) =
      Homeomorph.unitBall.symm ⟨(x : ℂ), mem_ball_zero_iff.2 hx⟩ := by
    change _ = (√(1 - ‖(x : ℂ)‖ ^ 2))⁻¹ • (x : ℂ)
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  refine ((Homeomorph.symm_apply_eq _).1 ?_).symm
  rw [e]
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  exact congrArg (fun y : Metric.ball (0 : ℂ) 1 => (y : ℂ))
    (Homeomorph.unitBall.apply_symm_apply ⟨(x : ℂ), _⟩)

/-- The points of the boundary circle go to `∞`. -/
theorem apply_mk_of_norm_eq_one (x : Canon.Skein.Disc) (hx : ‖(x : ℂ)‖ = 1) :
    sphereHomeomorph (Quotient.mk _ x) = OnePoint.infty := by
  by_contra h
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
  have h1 := Quotient.exact ((Homeomorph.symm_apply_eq _).2 hz)
  have hlt : ‖(Homeomorph.unitBall z : ℂ)‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall z).2
  have h2 : Canon.Skein.polygonCode 0 _ = Canon.Skein.polygonCode 0 x := h1
  rw [Canon.Skein.polygonCode, Canon.Skein.polygonCode, if_pos hlt, if_neg hx.not_lt] at h2
  exact Sum.inl_ne_inr h2

/-- The centre of the disc goes to `0`. -/
theorem apply_mk_zero : sphereHomeomorph (Quotient.mk _ ⟨0, by simp⟩) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [apply_mk_of_norm_lt_one _ (by simp)]
  simp

/-- The point `3 / 5` of the disc goes to the point `3 / 4` of the plane. -/
theorem apply_mk_three_fifths (x : Canon.Skein.Disc) (hx : (x : ℂ) = 3 / 5) :
    sphereHomeomorph (Quotient.mk _ x) = ((3 / 4 : ℂ) : OnePoint ℂ) := by
  have h : ‖(x : ℂ)‖ = 3 / 5 := by
    rw [hx]
    simp
  have e : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [apply_mk_of_norm_lt_one _ (by rw [h]; norm_num), h, e, hx]
  norm_num

/-- The rotation of the disc by a complex number `u` of norm `1` goes to the rotation of the
sphere by `u`. -/
theorem apply_mk_mul (u : ℂ) (hu : ‖u‖ = 1) (x y : Canon.Skein.Disc) (h : (y : ℂ) = u * x) :
    sphereHomeomorph (Quotient.mk _ y) =
      OnePoint.map (fun z => u * z) (sphereHomeomorph (Quotient.mk _ x)) := by
  have hn : ‖(y : ℂ)‖ = ‖(x : ℂ)‖ := by rw [h, norm_mul, hu, one_mul]
  rcases (mem_closedBall_zero_iff.1 x.2).lt_or_eq with hx | hx
  · rw [apply_mk_of_norm_lt_one x hx, apply_mk_of_norm_lt_one y (hn.trans_lt hx), hn, h,
      OnePoint.map_some, mul_div_assoc]
  · rw [apply_mk_of_norm_eq_one x hx, apply_mk_of_norm_eq_one y (hn.trans hx), OnePoint.map_infty]

/-- The closed surface of genus `0` is homeomorphic to the unit sphere of `ℝ³`. -/
theorem nonempty_homeomorph_sphere :
    Nonempty (ClosedSurface 0 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨sphereHomeomorph.trans (onePointEquivSphereOfFinrankEq (by simp))⟩

end Published2.PolygonSurface.SphereSanity
