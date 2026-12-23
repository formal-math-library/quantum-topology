/-
The nullity of the linking matrix of a framed link in the 3-sphere.
-/
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The nullity of a framed link

The linking matrix of a framed link in the 3-sphere has the framings on the diagonal and the
linking numbers of the components off it.  Its nullity is the dimension of its kernel; for a
surgery presentation this is the first Betti number of the 3-manifold that is presented.

## Main definitions

* `Published3.Knot.linkingNullity L`: the nullity of the linking matrix of `L`.
-/

open scoped Manifold

namespace Published3.Knot

/-- The nullity `ν(L)` of the linking matrix of a framed link `L` in the 3-sphere: the number of
components minus the rank, over the rational numbers, of the symmetric matrix with the framings
on the diagonal and the linking numbers of the pairs of distinct components off it.

For a framed link `L` of `ℝ³` one uses `L.toSphere`.

See more: crane-kauffman-yetter-state-sum p.33
Convention: the linking matrix is `Knot.Link.linkingMatrix` of the underlying link with the integer framings, the self-linking numbers of the components; the empty link has nullity zero. -/
noncomputable def linkingNullity {n : ℕ}
    (L : _root_.Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : ℕ :=
  n - ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℚ)).rank

end Published3.Knot
