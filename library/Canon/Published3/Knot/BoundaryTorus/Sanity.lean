/-
Tests for the parametrised boundary tori of a link exterior.
-/
import Canon.Published3.Knot.BoundaryTorus
import Canon.Published3.Knot.SolidTorusMap
import Canon.Knot.Peripheral
import Canon.Lemmas.Knot.SphereTube

/-!
# Tests for `Published3.boundaryTorusHomeomorph`

* Example: for the standard tube of the great circle of the 3-sphere it is the parametrisation
  `(z, w) ↦ (z, w) / √2` of the Clifford torus.
* It is the restriction of the solid torus of the component to the boundary.
* The coordinate circles go to the parallel and to the meridian of the tube.
-/

namespace Published3

namespace BoundaryTorusSanity

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- Value: the first coordinate circle `S¹ × {1}` goes to the parallel, in its direction. -/
theorem boundaryTorusHomeomorph_exp_one (T : Knot.Tube L) (i : Fin n) (t : ℝ) :
    (boundaryTorusHomeomorph T i (Circle.exp t, 1) : M) = T.parallel i 0 t :=
  T.apply_arg_exp i t 1

/-- Value: the second coordinate circle `{1} × S¹` goes to the meridian, in its direction. -/
theorem boundaryTorusHomeomorph_one_exp (T : Knot.Tube L) (i : Fin n) (θ : ℝ) :
    (boundaryTorusHomeomorph T i (1, Circle.exp θ) : M) = T.meridian i 0 θ := by
  show T i (Complex.arg ((1 : Circle) : ℂ), (Circle.exp θ : ℂ)) = T i (0, _)
  rw [Circle.coe_one, Complex.arg_one, Circle.coe_exp]

/-- Property: the parametrisation of the boundary torus is the restriction of that of the solid
torus `Published3.solidTorusMap` to the boundary `S¹ × S¹` of `S¹ × D²`. -/
theorem solidTorusMap_torusInclusion (T : Knot.Tube L) (i : Fin n) (p : Circle × Circle) :
    solidTorusMap T i (Knot.torusInclusion p) = boundaryTorusHomeomorph T i p :=
  rfl

/-- Example: the boundary torus of the standard tube of the great circle in the 3-sphere is the
Clifford torus, and the point `(e^{is}, e^{it})` goes to `(e^{is}, e^{it}) / √2`. -/
theorem boundaryTorusHomeomorph_greatCircle (s t : ℝ) :
    (boundaryTorusHomeomorph (Knot.SphereTube.tube 0) 0 (Circle.exp s, Circle.exp t) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1 =
      (√2)⁻¹ • !₂[Real.cos s, Real.sin s, Real.cos t, Real.sin t] := by
  refine (congrArg Subtype.val ((Knot.SphereTube.tube 0).apply_arg_exp 0 s (Circle.exp t))).trans ?_
  show (Knot.SphereTube.rho (s, (Circle.exp t : ℂ)))⁻¹ • _ = _
  have h : Knot.SphereTube.rho (s, (Circle.exp t : ℂ)) = √2 := by
    rw [Knot.SphereTube.rho, Circle.norm_coe]
    norm_num
  rw [h, Knot.SphereTube.twist]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end BoundaryTorusSanity

end Published3
