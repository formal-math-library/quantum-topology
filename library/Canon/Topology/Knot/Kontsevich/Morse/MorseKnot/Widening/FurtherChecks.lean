import Canon.Topology.Knot.Kontsevich.Morse.MorseKnot

noncomputable section

open scoped ContDiff

namespace ParametrizedKnot

open Real

variable (f : ParametrizedKnot)

/-- The height of a knot is `2π`-periodic in `θ`: `height (θ + 2π) = height θ`, since it is
read off the point `e^{iθ}` of the circle.
Catalogue: qt-def-morse-knot. -/
theorem height_periodic : Function.Periodic f.height (2 * π) := fun θ => by
  show f (Circle.exp (θ + 2 * π)) 2 = f (Circle.exp θ) 2
  rw [Circle.periodic_exp θ]

/-- The height of a knot is a smooth function of `θ`: the last coordinate of the smooth map
`θ ↦ f (e^{iθ})`.
Catalogue: qt-def-morse-knot. -/
theorem contDiff_height_due : ContDiff ℝ ∞ f.height :=
  (contDiff_euclidean.1 f.contDiff') 2

/-- The chosen identification `z = x₀ + i x₁`: the horizontal coordinate of a knot at `θ` is the
first coordinate of `f (e^{iθ})` plus `i` times the second.
Catalogue: qt-def-morse-knot. -/
theorem horizontal_eq (θ : ℝ) :
    f.horizontal θ = (f (Circle.exp θ) 0 : ℂ) + (f (Circle.exp θ) 1 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [horizontal]

/-- The dictionary `ℝ³ = ℂ_z × ℝ_t`: the point `f (e^{iθ})` of the knot has coordinates
`(Re z, Im z, t)`, with `z` its horizontal coordinate and `t` its height at `θ`.
Catalogue: qt-def-morse-knot. -/
theorem apply_exp_eq_horizontal_height (θ : ℝ) :
    f (Circle.exp θ) = !₂[(f.horizontal θ).re, (f.horizontal θ).im, f.height θ] := by
  ext i
  fin_cases i <;> rfl

/-- On the trefoil, a chiral knot, the horizontal coordinate is `z(θ) = (2 + cos 3θ) e^{2iθ}`:
it turns twice counterclockwise about the `t`-axis in the plane `(Re z, Im z)`.
Catalogue: qt-def-morse-knot. -/
theorem horizontal_trefoil (θ : ℝ) :
    trefoil.horizontal θ =
      ((2 + cos (3 * θ) : ℝ) : ℂ) * Complex.exp ((2 * θ : ℝ) * Complex.I) := by
  have h3 : ((Circle.exp θ ^ 3 : Circle) : ℂ) = Complex.exp ((3 * θ : ℝ) * Complex.I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  have h2 : ((Circle.exp θ ^ 2 : Circle) : ℂ) = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    rw [← Circle.exp_nsmul, Circle.coe_exp, nsmul_eq_mul, Nat.cast_ofNat]
  apply Complex.ext
  · show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).re = _
    rw [h3, h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · show (2 + ((Circle.exp θ ^ 3 : Circle) : ℂ).re) * ((Circle.exp θ ^ 2 : Circle) : ℂ).im = _
    rw [h3, h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end ParametrizedKnot
