/-
The spikes of an ideal triangulation at an ideal vertex.
-/
import Canon.Surface.IdealTriangulation.Vertex

/-!
# The spikes at an ideal vertex

The faces of an ideal triangulation are triangles whose corners are missing from the surface. Near a
missing corner the face is a spike that runs out towards a puncture. The spikes at one ideal vertex
are the pieces into which the triangulation cuts a small loop around the puncture, or a small arc
around it when it lies on the boundary.

## Main definitions

* `Published2.Triangulation.spikes T v`: the set of the spikes of `T` at the ideal vertex `v`.
-/

namespace Published2

namespace Triangulation

/-- The *spikes* of the ideal triangulation `T` at the ideal vertex `v`: the corners `(f, k)` of the
faces of `T` that lie at `v`. Every face has three spikes, one at each corner, and the tip of a
spike is an ideal vertex. A face with several corners at `v` has several spikes there.

See more: bonahon-liu-quantum-teichmuller-representations p.6 ; entries p.11672
Convention: a spike is given by its face `f` and the number `k` of the corner, where the side `k` of `f` starts; the ideal vertices are the punctures and the marked points on the boundary. -/
def spikes {S : Type*} [TopologicalSpace S] {F E : Type*} (T : Surface.IdealTriangulation S F E)
    (v : T.Vertex) : Set (F × Fin 3) :=
  {p | T.vertex p.1 p.2 = v}

end Triangulation

end Published2
