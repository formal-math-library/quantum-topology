/-
The elementary change of decoration of a decorated ideal triangulation in one of its triangles.
-/
import Canon.Surface.IdealTriangulation.Decorated

/-!
# The elementary change of decoration

A decorated ideal triangulation is changed in one triangle by moving the distinguished corner of
that triangle to the next corner.  These changes, with the flips of edges, generate the passage
between any two decorated ideal triangulations in Kashaev's quantization of Teichmüller space.

## Main definitions

* `DecoratedIdealTriangulation.changeDecoration τ t`: the decorated ideal triangulation `τ_t`.
-/

namespace DecoratedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The *elementary change of decoration* of a decorated ideal triangulation `τ` in its triangle
`t`: the decorated ideal triangulation `τ_t` with the same underlying ideal triangulation and
the same distinguished corners as `τ` in the triangles other than `t`, in which the
distinguished corner of `t` is the corner that follows the distinguished corner of `τ` in the
counterclockwise cyclic order of the corners of `t`.  The ideal vertices `0, 1, 2` of a face
follow each other counterclockwise for the orientation that the triangles give the surface, so
the corner `k` is followed by the corner `k + 1`.

See more: kashaev-quantization-teichmuller p.5
Convention: the orientation of the surface is the one in which the ideal vertices `0, 1, 2` of every face, and its sides `0, 1, 2`, follow each other counterclockwise, as in `Surface.IdealTriangulation`. -/
def changeDecoration [DecidableEq F] (τ : DecoratedIdealTriangulation S F E) (t : F) :
    DecoratedIdealTriangulation S F E :=
  { τ with corner := Function.update τ.corner t (τ.corner t + 1) }

end DecoratedIdealTriangulation
