/-
The vertices of the quiver of the punctured disc with two marked points (Schrader and Shapiro).
-/
import Canon.Cluster.TriangulationQuiver

/-!
# The vertices of the `D_n`-quiver

The disc with one puncture and two marked points is cut into two triangles.  A vertex of the
`D_n`-quiver is a point of the `(n + 1)`-triangulation of one of them; of two glued points only
the one on the side `AB` is a vertex.

## Main definitions

* `QuantumGroup.ClusterRealisation.DiscVertex n`: the vertices of the `D_n`-quiver.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster

/-- The vertices of the `D_n`-quiver: a triangle (`side` is `false` for the left one, `true` for
the right one) and a vertex of it with positive weight of the corner `B`, so that of two glued
vertices the one on the side `AB` is taken.

See more: schrader-shapiro-cluster-realization-u p.12 -/
@[ext]
structure DiscVertex (n : ℕ) : Type where
  /-- The triangle: `false` for the left one, `true` for the right one. -/
  side : Bool
  /-- The point in the triangle. -/
  point : TriangleVertex (n + 1)
  /-- The weight of the corner `B` is positive. -/
  pos : 0 < point.y
deriving DecidableEq

namespace DiscVertex

/-- A vertex is the pair of its triangle and its point. -/
def equivProd (n : ℕ) : Bool × {p : TriangleVertex (n + 1) // 0 < p.y} ≃ DiscVertex n where
  toFun a := ⟨a.1, a.2.1, a.2.2⟩
  invFun a := (a.side, ⟨a.point, a.pos⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The quiver has finitely many vertices. -/
instance {n : ℕ} : Fintype (DiscVertex n) := Fintype.ofEquiv _ (equivProd n)

end DiscVertex

end QuantumGroup.ClusterRealisation
