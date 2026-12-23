/-
The image of a triangulation under a homeomorphism.
-/
import Canon.Triangulation.Basic

/-!
# Images of triangulations

A triangulation of a space `X` is a simplicial complex with a homeomorphism from its realisation
onto `X`.  A homeomorphism from `X` to a space `Y` carries it to a triangulation of `Y`.

## Main definitions

* `Published2.Triangulation.map T h`: the image of the triangulation `T` under the
  homeomorphism `h`.
-/

namespace Published2.Triangulation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **image of a triangulation** `T` of a space `X` under a homeomorphism `h` from `X` to a
space `Y`: the triangulation of `Y` with the simplicial complex of `T`, whose homeomorphism is the
one of `T` followed by `h`.  Its simplices in `Y` are the images of the simplices of `T` in `X`.

See more: standard textbooks -/
def map (T : TriangulationB X) (h : X ≃ₜ Y) : TriangulationB Y :=
  .ofHomeomorph T.complex (T.toHomeomorph.trans h)

end Published2.Triangulation
