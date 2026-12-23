/-
Diagrams of coloured links.
-/
import Canon.Diagram.Component
import Canon.Diagram.Presents
import Canon.Published3.Knot.ColouredLink

/-!
# Diagrams of coloured links

A diagram of a link whose components have colours is a diagram of the link in which every component
has the colour of the component of the link that it draws.  In terms of codes, a coloured diagram
is an oriented code with a colour for each of its components.

## Main definitions

* `Published3.IsColouredDiagramOf P o χ L`: the oriented code `(P, o)` with the colours `χ` on its
  components is a diagram of the coloured link `L` in `ℝ³`.
-/

open scoped Manifold

namespace Published3

/-- The oriented code `(P, o)` with the colour `χ a` on every component `a` is a diagram of the
coloured link `L` in `ℝ³`: the code is read off a plane diagram of the link, and `χ a` is the colour
of the component of the link that `a` draws.

The bijection `e` tells which component that is.  For a component with crossings it is the one on
which all of its darts lie.  Components without crossings have no darts; they correspond to the
components of the link that are drawn without crossings, in some order.

See more: standard textbooks
Convention: as for `Diagram.PD.IsDiagramOf`, a link stands for its isotopy class; the colours form any type. -/
def IsColouredDiagramOf {n : ℕ} {C : Type*} (P : Diagram.PD) (o : P.Orientation)
    (χ : P.Component → C)
    (L : ColouredLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n C) : Prop :=
  ∃ (D : Diagram.PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ)
    (e : P.Component ≃ Fin n), D.IsDiagramOf L.link ∧ P.IsMarking o D comp par ∧
      (∀ d, e (P.componentOf d) = comp d) ∧ ∀ a, χ a = L.colour (e a)

end Published3
