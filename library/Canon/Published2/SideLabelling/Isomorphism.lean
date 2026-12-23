/-
Isomorphisms of triangulations given by labelled triangles.
-/
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Isomorphisms of triangulations

An ideal triangulation of an oriented surface is given, up to homeomorphisms of the surface, by a
labelling `side : F → Fin 3 → E` of the sides of its triangles by edges, the sides of each triangle
being numbered counterclockwise. Which side of a triangle has the number `0` does not matter. So two
labellings give the same triangulation when their triangles correspond to each other and the sides
of corresponding triangles agree up to a rotation. The dual graphs are then isomorphic ribbon
graphs.

## Main definitions

* `Published2.SideLabelling.IsIsomorphism side side' σ`: the bijection `σ` of the edges comes from
  an isomorphism of the two triangulations.
-/

namespace Published2

namespace SideLabelling

variable {F E F' E' : Type*}

/-- The bijection `σ` from the edges of one triangulation to those of another is an *isomorphism* of
the two triangulations, given by the labellings `side : F → Fin 3 → E` and `side' : F' → Fin 3 → E'`
of the sides of their triangles by edges, `T.side` for an ideal triangulation `T`. This means that
the triangles of the first correspond one to one to those of the second, in such a way that `σ`
carries the three sides of each triangle, in their cyclic order, to the three sides of the
corresponding triangle.

The cyclic order at the triangles is the cyclic order at the vertices of the dual graph, so `σ` is
an isomorphism of the dual ribbon graphs.

See more: fock-goncharov-moduli-local-systems p.130
Convention: the sides of a triangle are numbered counterclockwise, starting anywhere; the isomorphism preserves the orientation, as an isomorphism of ribbon graphs does. -/
def IsIsomorphism (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') (σ : E ≃ E') : Prop :=
  ∃ φ : F ≃ F', ∀ f, ∃ r : Fin 3, ∀ k, side' (φ f) (k + r) = σ (side f k)

end SideLabelling

end Published2
