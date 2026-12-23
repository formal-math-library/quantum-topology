/-
Cusps of parametrised curves: the ordinary cusp and the two ways in which a cusp degenerates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Cusps of parametrised curves

A smooth parametrised plane curve has a singular point where its velocity vanishes.  The mildest
such point is the ordinary cusp, with the model `(t², t³)`.  Two conditions single out the worse
ones: the second and the third derivative may be linearly dependent, as for `(t², t⁴ + t⁵)`, or
the second derivative may vanish too, as for `(t³, t⁴)`.

## Main definitions

* `Published3.PlaneCurve.IsOrdinaryCusp γ t`: the curve `γ` has an ordinary cusp at `t`.
* `Published3.PlaneCurve.IsDegenerateCusp γ t`: the point at `t` is singular and no ordinary cusp.
* `Published3.PlaneCurve.ThreeLeMultiplicity γ t`: the first two derivatives of `γ` vanish at `t`.
-/

open scoped ContDiff

namespace Published3.PlaneCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parametrised curve `γ` has an **ordinary cusp** at the parameter `t`: it is smooth at `t`,
its first derivative vanishes there, and its second and third derivatives there are linearly
independent.  The model is the semicubical parabola `(t², t³)` at `0`.

See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 2.17 (after Bruce and Gaffney, 1982) (type A₂)
Convention: the curve may lie in any real normed space, the plane being the usual case. -/
def IsOrdinaryCusp (γ : ℝ → F) (t : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ t ∧ deriv γ t = 0 ∧
    LinearIndependent ℝ ![iteratedDeriv 2 γ t, iteratedDeriv 3 γ t]

/-- The parametrised curve `γ` has a **degenerate cusp** at the parameter `t`: it is smooth at `t`,
its first derivative vanishes there, and its second and third derivatives there are linearly
dependent.  These are the singular points that are no ordinary cusps, among them the ramphoid cusp
`(t², t⁴ + t⁵)` at `0`.  A standard treatment only has curves of finite type; here a constant curve counts
too, and so does a smooth arc that is run through too slowly, such as `(t³, 0)` at `0`.

See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369 (after Bruce and Gaffney, 1982) (types beyond A₂)
Convention: the curve may lie in any real normed space, the plane being the usual case. -/
def IsDegenerateCusp (γ : ℝ → F) (t : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ t ∧ deriv γ t = 0 ∧
    ¬ LinearIndependent ℝ ![iteratedDeriv 2 γ t, iteratedDeriv 3 γ t]

/-- The parametrised curve `γ` has **multiplicity at least three** at the parameter `t`: it is
smooth at `t` and its first and second derivatives both vanish there, as for `(t³, t⁴)` at `0`.  The
multiplicity of an ordinary cusp is two.  As for degenerate cusps, constant curves and smooth arcs
that are run through too slowly count.

See more: Borodzik, Dai, Mallick and Stoffregen, Reidemeister and movie moves for involutive links,
arXiv:2604.26369, Definition 5.12 (after Bruce and Gaffney, 1982) (multiplicity 3)
Convention: the curve may lie in any real normed space, the plane being the usual case. -/
def ThreeLeMultiplicity (γ : ℝ → F) (t : ℝ) : Prop :=
  ContDiffAt ℝ ∞ γ t ∧ deriv γ t = 0 ∧ iteratedDeriv 2 γ t = 0

end Published3.PlaneCurve
