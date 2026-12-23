/-
Homotopy of curves and of multicurves in a surface with marked points, after Muller.
-/
import Mathlib.Data.Multiset.Fintype
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Homotopic multicurves

Let `S` be a smooth surface, which may have a boundary and corners, and `M` a set of points of
`S`, the marked points. A curve in `(S, M)` is an immersion of a compact connected manifold of
dimension one, an interval or a circle, which sends the end points of the interval to marked
points and no other point to a marked point. Curves are deformed through curves only, and a
curve may be run backwards. A multicurve is a finite collection of curves with repetitions, and
two multicurves are homotopic when their curves can be matched so that matched curves are
homotopic.

Curves are given by parametrisations: an arc by a map of the interval `[0, 1]` and a loop by a
map of the line of period `1`.

## Main definitions

* `Skein.HomotopicMulticurves X Y`: the multicurves `X` and `Y` are homotopic.

The notions on which it rests are in the namespace `Skein.HomotopicMulticurves`:

* `IsMarkedCurve I M loop x`: the map `x` of the line parametrises a curve in the surface with
  the marked points `M`, a loop or an arc.
* `MarkedCurve I S M`: the curves in the surface `S` with the marked points `M`.
* `MarkedCurve.IsRegularHomotopy F`: the family `F s`, `s ∈ [0, 1]`, is a homotopy of curves.
* `MarkedCurve.Homotopic x y`: the curves `x` and `y` are homotopic.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.HomotopicMulticurves

/-- The set of parameters of a curve: the interval `[0, 1]` for an arc, and the whole line for a
loop, whose parametrisation has period `1`. -/
def MarkedCurve.domain (loop : Bool) : Set ℝ := if loop then univ else Icc 0 1

/-- The map `x` of the line parametrises a **curve** in the surface `S` with the set `M` of
marked points: an immersion into `S` of an interval, an *arc*, or of a circle, a *loop*, which
sends the two end points of the interval to marked points and no other point to a marked point.

An arc (`loop = false`) is a map of the interval `[0, 1]`, smooth with non-zero velocity there;
outside the interval `x` takes the value at the nearest end point, so that an arc is determined
by its points. A loop (`loop = true`) is a map of the line of period `1`, smooth with non-zero
velocity; it does not meet `M`. A curve may cross itself and may run along the boundary of
`S`. -/
def IsMarkedCurve {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] (M : Set S)
    (loop : Bool) (x : ℝ → S) : Prop :=
  (loop = true → Function.Periodic x 1) ∧
    (loop = false → ∀ t, x t = x (projIcc 0 1 zero_le_one t)) ∧
    ContMDiffOn 𝓘(ℝ) I ∞ x (MarkedCurve.domain loop) ∧
    (∀ t ∈ MarkedCurve.domain loop, mfderivWithin 𝓘(ℝ) I x (MarkedCurve.domain loop) t ≠ 0) ∧
    (loop = false → x 0 ∈ M ∧ x 1 ∈ M) ∧ ∀ t, (loop = true ∨ t ∈ Ioo 0 1) → x t ∉ M

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

variable (I S M) in
/-- The **curves** in the surface `S` with the set `M` of marked points: the arcs and the loops,
each with its parametrisation. -/
def MarkedCurve : Type _ := {c : Bool × (ℝ → S) // IsMarkedCurve I M c.1 c.2}

/-- Whether a curve is a loop; if not, it is an arc. -/
def MarkedCurve.loop (c : MarkedCurve I S M) : Bool := c.1.1

/-- The parametrisation of a curve. -/
def MarkedCurve.toFun (c : MarkedCurve I S M) : ℝ → S := c.1.2

/-- A **homotopy of curves** in `(S, M)`: a family `F s` of curves, one for every `s` in the
interval `[0, 1]`, all of them arcs or all of them loops, such that the point `(F s).toFun t`
is a smooth function of the pair `(s, t)`, and such that the two end points of the arcs do not
move. So at every time `s` the curve is immersed, the end points of an arc stay at their marked
points, and the other points stay off the marked points. -/
def MarkedCurve.IsRegularHomotopy (F : unitInterval → MarkedCurve I S M) : Prop :=
  (∀ s, (F s).loop = (F 0).loop) ∧
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => (F (projIcc 0 1 zero_le_one p.1)).toFun p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain (F 0).loop) ∧
    ((F 0).loop = false →
      ∀ s, (F s).toFun 0 = (F 0).toFun 0 ∧ (F s).toFun 1 = (F 0).toFun 1)

/-- Two curves `x` and `y` in `(S, M)` are **homotopic** when a homotopy of curves leads from
`x` to `y` or to `y` run backwards, the curve `t ↦ y (1 - t)`. So a homotopy class of curves
has no orientation. -/
def MarkedCurve.Homotopic (x y : MarkedCurve I S M) : Prop :=
  ∃ F : unitInterval → MarkedCurve I S M, MarkedCurve.IsRegularHomotopy F ∧ F 0 = x ∧
    ((F 1).toFun = y.toFun ∨ (F 1).toFun = fun t => y.toFun (1 - t))

end Skein.HomotopicMulticurves

namespace Skein

open HomotopicMulticurves Classical in
/-- **Homotopic multicurves.** A multicurve in the surface `S` with the set `M` of marked points
is a finite collection of curves in `(S, M)`, without order and with repetitions allowed: a
multiset of curves. Two multicurves `X` and `Y` are homotopic when there is a bijection from the
curves of `X` to the curves of `Y`, each curve counted as often as it occurs, which sends every
curve to a curve homotopic to it.

Here a curve is an immersed arc between marked points or an immersed loop, meeting `M` at the
end points of the arc only (`Skein.HomotopicMulticurves.IsMarkedCurve`), and two curves are
homotopic when one is deformed into the other, or into the other run backwards, through curves:
the curve stays immersed, the end points of an arc stay fixed, and no other point meets `M`
during the deformation (`Skein.HomotopicMulticurves.MarkedCurve.Homotopic`).

See more: muller-skein-cluster-marked-surfaces p.8
See more: muller-skein-cluster-marked-surfaces p.8
Convention: an arc is a map of `[0, 1]` and a loop a map of the line of period `1`; a homotopy is smooth in the time and the parameter together; the surface is any smooth two-dimensional manifold with corners, not required to be connected or Hausdorff, and `M` is any set of points. -/
def HomotopicMulticurves {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
    (X Y : Multiset (MarkedCurve I S M)) : Prop :=
  ∃ e : X ≃ Y, ∀ x : X, MarkedCurve.Homotopic x.1 (e x).1

end Skein
