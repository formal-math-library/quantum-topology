/-
The code of a plane diagram of a link with labelled components.
-/
import Canon.Diagram.Component
import Canon.Diagram.Presents

/-!
# Codes of plane diagrams with labelled curves

The components of a link are often labelled: numbered, to order them, or coloured.  A diagram of
such a link in the plane has labelled curves, and its planar diagram code has labelled components.
This file says when a labelled code describes a labelled plane diagram.

## Main definitions

* `Published.LinkDiagram.IsLabelledCodeOf`: a planar diagram code with labelled components describes
  a plane diagram with labelled curves.
-/

namespace Published

namespace LinkDiagram

open Diagram

variable {Λ : Type*} {k : ℕ}

/-- The oriented planar diagram code `(P, o)`, whose components carry the labels `c`, describes the
plane diagram `D`, whose curves carry the labels `l`.

This means that the components of the code correspond one to one to the curves of the diagram, `e`,
a component and its curve having the same label, and that the darts of the code have places on
these curves: the dart `d` sits at the point of parameter `par d` of the curve that corresponds to
its component.  There `P` records `D` (`Diagram.PD.IsMarking`): the crossings of the code are those
of the diagram, with the four darts of each in counterclockwise order and with the same over
strand, and the arcs and directions of the code are those of the curves.  A component of the code
without crossings has no darts; its curve is one that passes through no crossing.

See more: cdm-vassiliev-book p.21
See more: standard textbooks
Convention: labels of the components, numbers or colours, are added to the code and to the diagram; with one label for all, this is the second source's relation between a code and a diagram that realises it; the direction bit that `o` keeps for a component without crossings is not compared. -/
def IsLabelledCodeOf (P : PD) (o : P.Orientation) (c : P.Component → Λ) (D : PlaneDiagram k)
    (l : Fin k → Λ) : Prop :=
  ∃ (e : P.Component ≃ Fin k) (par : P.Dart → ℝ),
    (∀ a, l (e a) = c a) ∧ P.IsMarking o D (fun d => e (P.componentOf d)) par

end LinkDiagram

end Published
