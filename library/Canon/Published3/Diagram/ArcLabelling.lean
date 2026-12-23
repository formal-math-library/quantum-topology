/-
Labellings of the arcs of a plane diagram of a link.
-/
import Canon.Diagram.Plane

/-!
# Labellings of the arcs of a diagram

The undercrossings cut the curves of a diagram into arcs: an arc begins and ends at an undercrossing
and passes over every crossing on its way, and a curve that never passes under is one closed arc.  A
colouring of a diagram, or a family of generators for its Wirtinger presentation, begins with a
labelling of the arcs.  Here the label of an arc is recorded at the points that it runs through.

## Main definitions

* `Published3.IsArcLabelling D f`: the function `f` is a labelling of the arcs of the diagram `D`.
-/

namespace Published3

variable {n : ℕ}

/-- The diagram `D` has an undercrossing at the parameter `t` of its `i`-th curve: the curve runs
through a crossing there, and its branch is not the one that passes over. -/
def IsUndercrossing (D : Diagram.PlaneDiagram n) (i : Fin n) (t : ℝ) : Prop :=
  D i t ∈ D.crossings ∧ ¬ D.IsOver i t

/-- The function `f` is a *labelling of the arcs* of the plane diagram `D` by elements of `X`, a
function from the set of the arcs of `D` to `X`.  The arcs are the pieces into which the
undercrossings cut the curves of `D`; an arc runs on at an overcrossing.  The label of an arc is
recorded at all its points: `f i t` is the label of the arc through the point with the parameter `t`
on the `i`-th curve.  So `f` is a function on the circles, of period `2π` in the parameter, and
takes one value on every interval of parameters without an undercrossing.  Its value at an
undercrossing, where one arc ends and the next one begins, has no meaning.

See more: purcell-hyperbolic-knot-theory p.328
Convention: a labelling is given on the parameters of the curves instead of on the arcs; the values at undercrossings are arbitrary, of period `2π`. -/
def IsArcLabelling {X : Type*} (D : Diagram.PlaneDiagram n) (f : Fin n → ℝ → X) : Prop :=
  (∀ i, Function.Periodic (f i) (2 * Real.pi)) ∧
    ∀ i s t, (∀ u ∈ Set.uIcc s t, ¬ IsUndercrossing D i u) → f i s = f i t

end Published3
