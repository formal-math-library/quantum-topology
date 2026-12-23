/-
The three events that occur in a generic one-parameter family of plane curves.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Events in one-parameter families of plane curves

Seen from above, a knot in general position is an immersed plane curve with transverse double points
and without triple points.  When the knot moves in a generic way, this fails at isolated times only,
in one of three ways:

* `Published.PlaneCurve.IsCuspEvent`: the velocity vanishes at one point, an ordinary cusp, where a
  loop is born or dies (the first Reidemeister move);
* `Published.PlaneCurve.IsTangencyEvent`: two branches touch, and two double points are born or die
  (the second Reidemeister move);
* `Published.PlaneCurve.IsTripleEvent`: three branches pass through one point, and each of them moves
  over the crossing of the two others (the third Reidemeister move).

In each case the family passes through the exceptional curve with non-zero speed, to first order in
the time.  A family of curves is a function `c` of the time and of the parameter of the curve; for a
family `F` of long knots it is `fun u => (F u).proj`.
-/

open scoped ContDiff

namespace Published.PlaneCurve

/-- The smooth family `c` of plane curves has a *cusp event* at the time `e`.  The curve `c e` is
immersed except at one parameter `a`, its double points are transverse, and it has no triple point.
At `a` it has an ordinary cusp: the second and the third derivative are linearly independent.  The
family unfolds the cusp versally: as the time passes, the velocity at `a` leaves zero in a direction
which is not tangent to the cusp.

See more: standard textbooks -/
def IsCuspEvent (c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) ∧
    (∀ s t, s ≠ t → c e s = c e t → LinearIndependent ℝ ![deriv (c e) s, deriv (c e) t]) ∧
    (∀ s t u, c e s = c e t → c e t = c e u → s = t ∨ t = u ∨ s = u) ∧
    ∃ a, (∀ t, deriv (c e) t = 0 ↔ t = a) ∧
      LinearIndependent ℝ ![deriv^[2] (c e) a, deriv^[3] (c e) a] ∧
      LinearIndependent ℝ ![deriv^[2] (c e) a, deriv (fun u => deriv (c u) a) e]

/-- The smooth family `c` of plane curves has a *tangency event* at the time `e`.  The curve `c e`
is immersed, has no triple point, and all its double points are transverse except one, at the
parameters `a` and `b`, where the two branches are tangent.  They have different curvatures there,
and as the time passes they move apart: the difference of their motions is not tangent to them.

See more: standard textbooks -/
def IsTangencyEvent (c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) ∧ (∀ t, deriv (c e) t ≠ 0) ∧
    (∀ s t u, c e s = c e t → c e t = c e u → s = t ∨ t = u ∨ s = u) ∧
    ∃ a b, a ≠ b ∧ c e a = c e b ∧
      (∀ s t, s ≠ t → c e s = c e t →
        c e s = c e a ∨ LinearIndependent ℝ ![deriv (c e) s, deriv (c e) t]) ∧
      (∃ r : ℝ, deriv (c e) b = r • deriv (c e) a ∧ LinearIndependent ℝ
        ![deriv (c e) a, deriv^[2] (c e) b - r ^ 2 • deriv^[2] (c e) a]) ∧
      LinearIndependent ℝ ![deriv (c e) a, deriv (fun u => c u a - c u b) e]

/-- The smooth family `c` of plane curves has a *triple event* at the time `e`.  The curve `c e` is
immersed, two of its branches that meet are never tangent, and exactly one point `p` of the plane is
the image of more than two parameters, namely of three.  As the time passes, the three branches
through `p` do not stay concurrent: to first order in the time, no moving point remains on all of
them.

See more: standard textbooks -/
def IsTripleEvent (c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) ∧ (∀ t, deriv (c e) t ≠ 0) ∧
    (∀ s t, s ≠ t → c e s = c e t → LinearIndependent ℝ ![deriv (c e) s, deriv (c e) t]) ∧
    ∃ p, (c e ⁻¹' {p}).ncard = 3 ∧
      (∀ s t u, c e s = c e t → c e t = c e u → s = t ∨ t = u ∨ s = u ∨ c e s = p) ∧
      ¬ ∃ w, ∀ t, c e t = p → w - deriv (fun u => c u t) e ∈ Submodule.span ℝ {deriv (c e) t}

end Published.PlaneCurve
