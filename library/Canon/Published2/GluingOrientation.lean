/-
Orientations of a gluing of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.GroupTheory.Perm.Sign

/-!
# Orientations of a gluing of tetrahedra

* `Published2.GluingOrientation.IsOrientation`: the tetrahedra have coherent signs.
-/

namespace Published2.GluingOrientation

/-- The signs `s` orient a gluing of tetrahedra.  A tetrahedron with sign `1` has the orientation in
which the order `0, 1, 2, 3` of its vertices is positive, one with sign `-1` the opposite
orientation, and every triangle is glued to its partner by a map that reverses the orientations
induced from the two tetrahedra.

See more: barrett-westbury-pl-invariants p.19
Convention: the vertex map of a triangle is taken on all four vertices; it sends the vertex opposite the triangle to the one opposite its partner, so it is odd exactly when tetrahedra with equal signs induce opposite orientations. -/
def IsOrientation {τ : Type*} (g : TetrahedralGluing τ) (s : τ → ℤˣ) : Prop :=
  ∀ f, s (g.partner f).1 = -(Equiv.Perm.sign (g.vertexMap f) * s f.1)

end Published2.GluingOrientation
