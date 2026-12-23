/-
The closure of a long knot in the 3-sphere, and isotopy of long knots inside a ball.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Links3.Knot.LongKnotClosure

/-!
# Closures of long knots

In the 3-sphere the two ends of a long knot of `ℝ³` meet at the point at infinity, and the long knot
becomes a knot.  Long knots whose knotted part lies in a fixed ball are compared by isotopies that
stay in this ball.

## Main definitions

* `Published3.LongKnot.closure J`: the knot of the 3-sphere that the long knot `J` and the point at
  infinity form.
* `Published3.LongKnot.IsotopicWithin R J J'`: the long knots `J` and `J'` are isotopic inside the
  ball of radius `R`.
-/

open scoped Manifold ContDiff

namespace Published3.LongKnot

/-- The **closure** of the long knot `J`: the knot of the 3-sphere `ℝ³ ∪ {∞}` that `J` and the point
at infinity form, run through in the direction of `J`.

See more: budney-jsj-knot-complements p.17 ; goussarov-polyak-viro-virtual p.6
Convention: `ℝ³` lies in the 3-sphere by the inverse stereographic projection `Knot.stereoInv`, and the point at infinity is its pole; the angle `θ` of the closed knot stands for the parameter `tan (θ / 2)` of the long knot. -/
noncomputable def closure (J : Knot.LongKnot) :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.Link.ofSphereCurve (fun _ => closedCurve J) (fun _ => contDiff_closedCurve J)
    (fun _ => closedCurve_mem_sphere J) (fun _ => periodic_closedCurve J)
    (fun _ => deriv_closedCurve_ne_zero J)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, closedCurve_injective J h⟩)

/-- The long knots `J` and `J'` are **isotopic inside the ball** of radius `R` about the origin: a
smooth family `F u` of long knots joins `J = F 0` to `J' = F 1`, and each of them is the fixed
straight line outside the ball and has all the rest of its points inside.

See more: budney-jsj-knot-complements p.17
See more: goussarov-polyak-viro-virtual p.6
Convention: the long knots are curves, as in the second source, where the first one has tubular neighbourhoods of framing zero; the knotted part is kept in a round ball, where the first source uses a cylinder; the family is indexed by all real numbers, with the two long knots at `0` and `1`. -/
def IsotopicWithin (R : ℝ) (J J' : Knot.LongKnot) : Prop :=
  ∃ F : ℝ → Knot.LongKnot, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) ∧
    (∀ u t, R ≤ |t| → F u t = Knot.LongKnot.line t) ∧ (∀ u t, |t| < R → ‖F u t‖ < R) ∧
    F 0 = J ∧ F 1 = J'

end Published3.LongKnot
