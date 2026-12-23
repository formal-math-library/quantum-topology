import Canon.Diagram.CheckerboardColouring
import Canon.Diagram.Component

/-!
# Checkerboard colourings of sublinks

Erasing some components of a link diagram leaves a diagram whose regions are unions of regions of
the old one, so that its checkerboard colourings are colourings of the regions of the old diagram.

## Main definition

* `Published3.LinkDiagram.IsSublinkColouring D S χ`: the colouring `χ` of the regions of `D` is a
  checkerboard colouring of the components in `S`.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The colouring `χ` of the regions of the link diagram `D` is a **checkerboard colouring of the
sublink** with the components in `S`: on the two sides of an arc of `D` it has different colours if
the arc belongs to a component in `S`, and the same colour if not. So `χ` is a colouring of the
larger regions that are left when the other components are erased, and a checkerboard colouring of
that diagram.

Original citation: Kauffman, On Knots.
See more: standard notion (Moffatt, Unsigned state models for the Jones polynomial, arXiv:0710.4152, Section
4.1; Purcell, Hyperbolic Knot Theory, arXiv:2002.12652, 11.2; Yasuhara, An elementary proof for that
all unoriented spanning surfaces of a link are related by attaching/deleting tubes and Möbius bands,
arXiv:1307.5388)
Convention: the regions are coloured through their corners, as in `Diagram.PD.IsCheckerboardColouring`. -/
def IsSublinkColouring (D : PD) (S : Set D.Component) (χ : D.Dart → Bool) : Prop :=
  (∀ d, χ (D.nextCorner d) = χ d) ∧ ∀ d, χ (D.edge d) ≠ χ d ↔ D.componentOf d ∈ S

end Published3.LinkDiagram
