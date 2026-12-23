/-
Diagrams of a framed link together with a coloured ribbon graph in its complement.
-/
import Canon.RibbonGraph.Monoidal

/-!
# Surgery diagrams with a ribbon graph

A closed oriented 3-manifold with a coloured ribbon graph in it is presented by a framed link
`L = L₁ ∪ ⋯ ∪ Lₙ` in space and a coloured ribbon graph `Ω` in the complement of `L`: surgery on the
3-sphere along `L` turns `Ω` into the given graph.

## Main definition

* `Published3.SurgeryDiagram C`: the union `L ∪ Ω`, drawn in the cube, with the components of `L`
  numbered.
-/

open CategoryTheory RibbonGraphB

universe v u

namespace Published3

/-- A **surgery diagram** with a ribbon graph: a framed link `L = L₁ ∪ ⋯ ∪ Lₙ` with numbered,
oriented components and a `C`-coloured ribbon graph `Ω` in the complement of `L`, both in the cube.

The union `L ∪ Ω` is one ribbon graph of the cube without free ends, `diagram`.  The component `L_i`
is an annulus of it, `component i`; its core is oriented by the direction of the annulus and framed
by the annulus.  The graph `Ω` consists of all other ribbons and annuli and of all coupons.  Both
`L` and `Ω` may be empty.

That surgery along `L` turns `Ω` into a given ribbon graph of a given 3-manifold is
`CGP.IsSurgeryPresentation`.

See more: turaev-virelizier-3-dimensional-homotopy p.27
See more: bcgp-non-semisimple-tqft p.8
Convention: the link is not coloured in the sources; the colours which the annuli `component i` carry in `diagram` play no role, and are replaced where the link is coloured. -/
structure SurgeryDiagram (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The number `n` of components of the link `L`. -/
  numComponents : ℕ
  /-- The union `L ∪ Ω` of the link and the graph. -/
  diagram : Diagram (Boundary.empty : Boundary C) Boundary.empty
  /-- The component `L_i` of the link, as an edge of the union; different numbers give different
  edges. -/
  component : Fin numComponents ↪ Fin diagram.graph.ribbons
  /-- The components of the link are annuli. -/
  annular_component (i : Fin numComponents) : diagram.graph.annular (component i) = true

end Published3
