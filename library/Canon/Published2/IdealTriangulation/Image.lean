/-
The image of an ideal triangulation under a homeomorphism.
-/
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The image of an ideal triangulation

A homeomorphism from a surface `S` to a surface `S'` carries every ideal triangulation of `S` to an
ideal triangulation of `S'`.  In particular the diffeomorphisms of a surface act on its ideal
triangulations.

## Main definitions

* `Published2.IdealTriangulation.image φ T`: the image `φ(T)`.
-/

namespace Published2.IdealTriangulation

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {F E : Type*}

/-- The **image** `φ(T)` of an ideal triangulation `T` of a surface `S` under a homeomorphism `φ`
from `S` to a surface `S'`.  Its faces and edges are the images of those of `T`, with the same
labels: the characteristic map of a face of `φ(T)` is that of the same face of `T`, followed by `φ`.

See more: bonahon-liu-quantum-teichmuller-representations p.32
See more: bonahon-liu-quantum-teichmuller-representations p.32
See more: bonahon-liu-quantum-teichmuller-representations p.33 -/
def image (φ : S ≃ₜ S') (T : Surface.IdealTriangulation S F E) :
    Surface.IdealTriangulation S' F E :=
  T.congr φ

end Published2.IdealTriangulation
