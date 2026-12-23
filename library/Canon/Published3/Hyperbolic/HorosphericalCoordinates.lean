/-
Horospherical coordinates of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Horospherical coordinates

The horospheres about a point at infinity foliate hyperbolic 3-space.  A point is described by the
signed distance `t` of its horosphere from a fixed one and by the Euclidean coordinates of its
projection to that one.  In these coordinates the metric is `dt² + e^{2t} (dx₁² + dx₂²)`.

## Main definition

* `Published3.horosphericalCoordinates`: the coordinates `(t, x₁, x₂)` about the point `∞` of the
  upper half-space model, as a homeomorphism onto `ℝ³`.
-/

noncomputable section

open Hyperbolic

namespace Published3

/-- The horospherical coordinates `(t, x₁, x₂)` of hyperbolic 3-space, about the point at infinity
`∞` of the upper half-space: the point `(x₂ + i x₁, τ)` of height `τ` has `t = -log τ`.  The
surfaces `t = constant` are the horospheres about `∞`, and `t` is the distance between them,
increasing away from `∞`.  The coordinates are a positively oriented homeomorphism onto `ℝ³`, and
the metric is `dt² + e^{2t} (dx₁² + dx₂²)`.

See more: thurston-gt3m-notes p.308
See more: thurston-gt3m-notes p.308
See more: thurston-gt3m-notes p.310
Convention: the coordinates are those about `∞` in the upper half-space model, with `t = 0` at height one; about another point at infinity they are composed with an isometry; the half-space of the points `(x + i y, τ)` is oriented by `(x, y, τ)`. -/
def horosphericalCoordinates : UpperHalfSpace ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[-Real.log p.t, p.z.im, p.z.re]
  invFun x := UpperHalfSpace.mk ⟨x 2, x 1⟩ (Real.exp (-x 0)) (Real.exp_pos _)
  left_inv p := UpperHalfSpace.ext rfl (by
    simp [Real.exp_log p.t_pos])
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_subtype_val
    have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_subtype_val
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (ht.log fun p => p.t_pos.ne').neg
    · exact Complex.continuous_im.comp hz
    · exact Complex.continuous_re.comp hz
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2)
        (by fun_prop))

end Published3

end
