/-
Knots as periodic curves and as maps of the circle.
-/
import Canon.Knot.Basic
import Canon.Topology.Knot.Isotopy

/-!
# From a periodic curve to a map of the circle

A knot in `ℝ³` is described in this library in two ways: as a `Knot.Link` with one component, a
smooth `2π`-periodic curve `ℝ → ℝ³`, and as a `ParametrizedKnot`, a map of the unit circle of `ℂ`
into `ℝ³` that is smooth in the angle.  This file passes from the first description to the
second: a periodic curve `γ` gives the map `z ↦ γ (arg z)` of the circle.

## Main definitions

* `Knot.Link.toParametrizedKnot`: the map of the circle of a knot given as a periodic curve.
-/

open scoped Manifold ContDiff

namespace Knot

/-- A `2π`-periodic function takes the same value at the argument of `e^{it}` and at `t`. -/
theorem apply_arg_exp {X : Type*} {γ : ℝ → X} (hγ : Function.Periodic γ (2 * Real.pi)) (t : ℝ) :
    γ (Complex.arg (Circle.exp t)) = γ t := by
  rw [Circle.coe_exp, Complex.arg_exp_mul_I]
  have h := self_sub_toIocMod (mul_pos two_pos Real.pi_pos) (-Real.pi) t
  have e : toIocMod (mul_pos two_pos Real.pi_pos) (-Real.pi) t =
      t - toIocDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) t • (2 * Real.pi) := by
    rw [← h]
    ring
  rw [e]
  exact hγ.sub_zsmul_eq _

namespace Link

/-- The knot `K`, a `2π`-periodic curve in `ℝ³`, as a map of the unit circle of `ℂ`: the point
`z` of the circle goes to the point of the curve at the parameter `arg z`, so that `e^{it}` goes
to the point at the parameter `t`. -/
noncomputable def toParametrizedKnot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ParametrizedKnot where
  toFun z := K 0 (Complex.arg z)
  injective' z w h := by
    obtain ⟨-, k, hk⟩ := K.injective h
    rw [← Circle.exp_arg z, ← Circle.exp_arg w, Circle.exp_eq_exp]
    exact ⟨k, by linarith⟩
  contDiff' := by
    have e : (fun t : ℝ => K 0 (Complex.arg (Circle.exp t))) = K 0 :=
      funext fun t => apply_arg_exp (K.periodic 0) t
    rw [e]
    exact K.contDiff 0
  deriv_ne_zero' t := by
    have e : (fun t : ℝ => K 0 (Complex.arg (Circle.exp t))) = K 0 :=
      funext fun t => apply_arg_exp (K.periodic 0) t
    rw [e]
    exact K.deriv_ne_zero 0 t

end Link

end Knot
