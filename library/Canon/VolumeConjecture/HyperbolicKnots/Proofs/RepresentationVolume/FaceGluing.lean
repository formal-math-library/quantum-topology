import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Fin.SuccPred

/-!
# Gluing the faces of tetrahedra by a group

Tetrahedra with vertices in a set on which a group acts, and points on their edges.  A group element
glues a face to a face if it carries the vertices and the points on the edges to each other in
order.

## Main definitions

* `KashaevVolumeConjecture.GluesFace`
-/

namespace KashaevVolumeConjecture

variable {G B H ι : Type*} [Group G] [MulAction G B] [MulAction G H]

/-- The group element `γ` carries the face `f` of the tetrahedra with the vertices `v` and the
points `y` on the edges to the face `f'`. -/
def GluesFace (γ : G) (v : ι → Fin 4 → B) (y : ι → Fin 4 → Fin 4 → H) (f f' : ι × Fin 4) : Prop :=
  (∀ j, γ • v f.1 (f.2.succAbove j) = v f'.1 (f'.2.succAbove j)) ∧
    ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
      y f'.1 (f'.2.succAbove i) (f'.2.succAbove j)

end KashaevVolumeConjecture
