/-
The standard diagrams of the trefoil knots.
-/
import Canon.Diagram.Basic
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Knot.TrefoilCrossings

/-!
# The standard diagrams of the trefoil knots

The trefoil on a torus of revolution, seen from above, is a closed plane curve with three
transversal double points.  This picture is the standard diagram of the trefoil; exchanging over and
under at its crossings gives the diagram of the mirror image.

## Main definitions

* `Published.Diagram.leftTrefoilDiagram`: the standard plane diagram of the left trefoil; that of
  the right trefoil is its mirror image `leftTrefoilDiagram.mirror`.
* `Published.Diagram.trefoilCode`: the code of the standard diagram of the right-handed or of the
  left-handed trefoil.
-/

open Diagram

namespace Published.Diagram

/-- Two points of the left trefoil lie on one vertical line exactly when their first two
coordinates, as real functions of the parameter, agree. -/
theorem vertProj_leftTrefoil_eq_iff {i j : Fin 1} {s t : ℝ} :
    vertProj (Knot.leftTrefoil i s) = vertProj (Knot.leftTrefoil j t) ↔
      TrefoilProjection.x s = TrefoilProjection.x t ∧
        TrefoilProjection.y s = TrefoilProjection.y t := by
  constructor
  · intro h
    exact ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1⟩
  · rintro ⟨h0, h1⟩
    ext k
    fin_cases k
    · exact h0
    · exact h1

/-- The determinant of the planar velocities of the left trefoil at two parameters. -/
theorem planeDet_deriv_leftTrefoil (i j : Fin 1) (s t : ℝ) :
    planeDet (vertProj (deriv (Knot.leftTrefoil i) s)) (vertProj (deriv (Knot.leftTrefoil j) t)) =
      TrefoilProjection.dx s * TrefoilProjection.dy t -
        TrefoilProjection.dy s * TrefoilProjection.dx t := by
  show deriv Knot.trefoilCurve s 0 * deriv Knot.trefoilCurve t 1 -
    deriv Knot.trefoilCurve s 1 * deriv Knot.trefoilCurve t 0 = _
  rw [Knot.deriv_trefoilCurve_apply_zero, Knot.deriv_trefoilCurve_apply_zero,
    Knot.deriv_trefoilCurve_apply_one, Knot.deriv_trefoilCurve_apply_one]

/-- The planar part of the velocity of the left trefoil vanishes nowhere. -/
theorem vertProj_deriv_leftTrefoil_ne_zero (i : Fin 1) (t : ℝ) :
    vertProj (deriv (Knot.leftTrefoil i) t) ≠ 0 := by
  intro h
  refine TrefoilProjection.velocity_ne_zero t ⟨?_, ?_⟩
  · rw [← Knot.deriv_trefoilCurve_apply_zero]
    exact congrFun (congrArg WithLp.ofLp h) 0
  · rw [← Knot.deriv_trefoilCurve_apply_one]
    exact congrFun (congrArg WithLp.ofLp h) 1

/-- Where the left trefoil passes twice over a point of the plane, its two branches are seen in
different directions. -/
theorem linearIndependent_deriv_leftTrefoil (i j : Fin 1) (s t : ℝ)
    (h : vertProj (Knot.leftTrefoil i s) = vertProj (Knot.leftTrefoil j t))
    (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![vertProj (deriv (Knot.leftTrefoil i) s),
      vertProj (deriv (Knot.leftTrefoil j) t)] := by
  refine linearIndependent_of_planeDet_ne_zero ?_
  rw [planeDet_swap, neg_ne_zero, planeDet_deriv_leftTrefoil]
  rcases (TrefoilProjection.same_projection_iff s t).1 (vertProj_leftTrefoil_eq_iff.1 h) with
    hk | ⟨h0, k, hk⟩
  · exact absurd ⟨Subsingleton.elim i j, hk⟩ hne
  · exact TrefoilProjection.transverse_of_double_point h0 hk

/-- The left trefoil passes at most twice over a point of the plane. -/
theorem sameParam_of_leftTrefoil (i j k : Fin 1) (s t u : ℝ)
    (h : vertProj (Knot.leftTrefoil i s) = vertProj (Knot.leftTrefoil j t))
    (h' : vertProj (Knot.leftTrefoil j t) = vertProj (Knot.leftTrefoil k u)) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u :=
  (TrefoilProjection.no_triple_point (vertProj_leftTrefoil_eq_iff.1 h)
    (vertProj_leftTrefoil_eq_iff.1 h')).imp (fun hk => ⟨Subsingleton.elim i j, hk⟩)
    (Or.imp (fun hk => ⟨Subsingleton.elim j k, hk⟩) fun hk => ⟨Subsingleton.elim i k, hk⟩)

/-- The standard diagram of the left trefoil, as a plane diagram: the projection of the left trefoil
to the `(x, y)`-plane, that is the closed curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t)`,
which has three crossings; the branch that passes over at a crossing is the one that lies higher on
the trefoil.  The standard diagram of the right trefoil is its mirror image.

See more: cdm-vassiliev-book p.19
See more: cdm-vassiliev-book p.21
Convention: the picture is seen from above, from the positive side of the `z`-axis, and keeps the parametrization of the left trefoil. -/
noncomputable def leftTrefoilDiagram : PlaneDiagram 1 :=
  PlaneDiagram.ofLink Knot.leftTrefoil vertProj_deriv_leftTrefoil_ne_zero
    linearIndependent_deriv_leftTrefoil sameParam_of_leftTrefoil

/-- The arcs of the standard diagram of the trefoil.  The three crossings are numbered `0`, `1`, `2`
in cyclic order, and each is joined to the next by two arcs, which leave it at its ends `1` and `2`
and arrive at the ends `0` and `3` of the next crossing. -/
def trefoilArc : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (c, 0) => (c - 1, 1)
  | (c, 1) => (c + 1, 0)
  | (c, 2) => (c + 1, 3)
  | (c, 3) => (c - 1, 2)

/-- The arcs of the standard diagram of the trefoil are drawn in the plane. -/
instance isPlanarPairing_trefoilArc : Fact (IsPlanarPairing trefoilArc) :=
  ⟨by decide⟩

/-- The code of the standard diagram of a trefoil knot, with three crossings: of the right-handed
trefoil if `right` is true, and of its mirror image, the left-handed trefoil, if `right` is false.
The strand through the ends `1` and `3` of every crossing passes over in the right-handed trefoil
and under in the left-handed one.

See more: bar-natan-khovanov-2002 p.17
Convention: the source draws the right-handed trefoil `X1524 X5362 X3146`; its crossings are `0`, `1`, `2` in this order, and the ends of a crossing are numbered in the order of its symbol. The left-handed trefoil is the mirror image. -/
def trefoilCode (right : Bool) : PD where
  numCrossings := 3
  edge := trefoilArc
  isOver := PD.overOfOdd fun _ => right
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

end Published.Diagram
