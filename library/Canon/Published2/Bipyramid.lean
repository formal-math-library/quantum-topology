/-
Bipyramids in triangulations by glued tetrahedra.
-/
import Canon.ThreeDIndex.Moves

/-!
# Bipyramids in triangulations

Two tetrahedra of a triangulation with a common face form a bipyramid over a triangle.  This is
where a 2–3 move can be made (`TuraevViro.GluedTetrahedra.TwoThreeMove`).

## Main definition

* `Published2.Bipyramid T`: two tetrahedra of `T` glued along a face, with named vertices.
-/

namespace Published2

open Equiv TuraevViro TuraevViro.GluedTetrahedra

/-- A **bipyramid** in a triangulation `T`: two distinct tetrahedra `T₄` and `T₀` of `T` that are
glued along a face, with their vertices named as those of a bipyramid with the poles `0` and `4` and
the vertices `1`, `2`, `3` on the equator.  The tetrahedron `Tᵢ` has all these vertices but `i`, and
the two have the face `123` in common.

See more: ghrs-1-efficient-triangulations p.50
See more: ghrs-1-efficient-triangulations p.7 -/
structure Bipyramid {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) where
  /-- The tetrahedra `T₄` and `T₀`. -/
  tet : Fin 2 → T.Tet
  /-- The tetrahedra are distinct. -/
  tet_injective : Function.Injective tet
  /-- The positions of the vertices of `T₄` in the order `0`, `1`, `2`, `3` and of those of `T₀` in
  the order `1`, `2`, `3`, `4`. -/
  order : Fin 2 → Perm (Fin 4)
  /-- The side of `T₄` opposite to the vertex `0` is a side of `T₀`, with the same names of the
  vertices. -/
  glue : ∀ a, (missedOld 0).succAbove (order 0 a) = 0 →
    (T.neighbourSide (tet 0) a).1 = tet 1 ∧
      ∀ v, v ≠ a → (missedOld 1).succAbove (order 1 (T.gluingPerm (tet 0) a v)) =
        (missedOld 0).succAbove (order 0 v)

end Published2
