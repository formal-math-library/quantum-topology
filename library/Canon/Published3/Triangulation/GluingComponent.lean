/-
The component of a tetrahedron in a triangulation by glued tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Logic.Relation

/-!
# Components of a triangulation

The space glued from a family of tetrahedra need not be connected.  Each of its components is
triangulated by the tetrahedra that can be reached from one of them through glued faces.

## Main definitions

* `Published3.componentTetrahedra g t`: the tetrahedra in the component of the tetrahedron `t`.
* `Published3.gluingComponent g t`: the triangulation formed by them.
-/

namespace Published3

universe u

variable {τ : Type u}

/-- The tetrahedra in the component of the tetrahedron `t` of the triangulation `g`: those that are
reached from `t` by passing through glued faces, from one tetrahedron to the next. -/
def componentTetrahedra (g : TetrahedralGluing τ) (t : τ) : Set τ :=
  {s | Relation.ReflTransGen (fun s s' => ∃ a : Fin 4, (g.partner (s, a)).1 = s') t s}

/-- The component of the tetrahedron `t` in the triangulation `g`: the triangulation formed by the
tetrahedra that are reached from `t` through glued faces, with all their faces glued as in `g`.

See more: schleimer-sphere-recognition-lies p.26
Convention: the component is named by one of its tetrahedra; all faces of the triangulation are glued, and the number of its tetrahedra may be infinite. -/
def gluingComponent (g : TetrahedralGluing τ) (t : τ) :
    TetrahedralGluing (componentTetrahedra g t) where
  partner f := (⟨(g.partner (f.1, f.2)).1, f.1.2.tail ⟨f.2, rfl⟩⟩, (g.partner (f.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1, f.2)
  partner_partner f :=
    have h := Prod.ext_iff.1 (g.partner_partner (f.1, f.2))
    Prod.ext (Subtype.ext h.1) h.2
  partner_ne f h := g.partner_ne (f.1, f.2)
    (Prod.ext (congrArg Subtype.val (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
  vertexMap_self f := g.vertexMap_self (f.1, f.2)
  vertexMap_partner f := g.vertexMap_partner (f.1, f.2)

end Published3
