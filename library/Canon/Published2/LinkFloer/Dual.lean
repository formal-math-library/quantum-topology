/-
The dual of a Heegaard diagram of a link: its two families of circles interchanged.
-/
import Canon.Published2.DualDiagram
import Canon.Published2.LinkFloer.Diagram

/-!
# The dual of a Heegaard diagram of a link

Interchanging the two families of circles of a Heegaard diagram of an oriented link `L` in an
oriented three-manifold `Y`, and keeping the basepoints of each kind, gives a diagram of the
reversed link `-L` in `-Y`.

## Main definition

* `Published2.LinkFloer.LinkDiagram.dual`: the diagram with its two families of circles
  interchanged.
-/

namespace Published2.LinkFloer

/-- The *dual* `(Σ, β, α, w, z)` of the Heegaard diagram `(Σ, α, β, w, z)` of a link: the surface
with its orientation and complex structure, the basepoints `w` and the basepoints `z` are kept, and
the two families of circles change their roles.  If the given diagram is one of the oriented link
`L` in the oriented three-manifold `Y`, then its dual is a diagram of the link `-L`, with every
component reversed, in `-Y`.

See more: hendricks-manolescu-involutive-heegaard-floer p.20 ; ozsvath-szabo-knot-invariants p.21
Convention: neither the orientation of the surface nor the roles of `w` and `z` change; if both changed as well, the result would be a diagram of `L` in `Y` again. -/
def LinkDiagram.dual (D : LinkDiagram) : LinkDiagram where
  toPointedDiagram := dualDiagram D.toPointedDiagram
  z := D.z
  basepoint_injective := D.basepoint_injective
  lower_component_z := D.upper_component_z
  upper_component_z := D.lower_component_z

end Published2.LinkFloer
