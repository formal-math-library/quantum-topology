/-
The vertex and edge functions of three affine flags.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.Skein.Teichmuller.Higher.Coordinates

/-!
# The functions of an `m`-triangulated triangle with three affine flags

The moduli space of triples of affine flags of `K ^ m` has a coordinate for every vertex of the
`m`-triangulation of a triangle, a determinant of vectors of the three flags.

## Main definition

* `Published3.triangleMinor x p`: the coordinate at the vertex `p`.
-/

namespace Published3

/-- The **vertex function** `Δ_{a,b,c}(X, Y, Z)` of three affine flags at the corners of a triangle,
at the vertex `p` of its `m`-triangulation whose weights at these corners are `a`, `b`, `c`: the
determinant of the first `a` vectors of `X`, the first `b` of `Y` and the first `c` of `Z`.  On a
side one of the weights is `0`, and this is the edge function of the two flags at its ends.

See more: fock-goncharov-moduli-local-systems p.132
See more: fock-goncharov-moduli-local-systems p.133
Convention: each affine flag is given by one of its frames, a list of m vectors; the corners 0, 1, 2 follow each other counterclockwise, and the volume form is the determinant. -/
def triangleMinor {K : Type*} [Field K] {m : ℕ} (x : Fin 3 → Fin m → Fin m → K)
    (p : Cluster.TriangleVertex m) : K :=
  HigherTeichmuller.wedgeMinor x (Cluster.faceWeight p)

end Published3
