/-
The developing map of an ideal triangulation with given shear coordinates.
-/
import Canon.QuantumTeichmuller.InnerChekhovFock
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Developing maps

A framed local system on a punctured surface, for the group `PGL₂` of a field `K`, is an equivariant
map from the cusps of the universal cover to the projective line over `K`.  It has a coordinate at
every inner edge of an ideal triangulation, the cross-ratio of the four vertices of the two
triangles along the edge. A map of the cusps is recovered from the coordinates by placing the lifted
triangles one after the other.

## Main definitions

* `Published2.Penner.IsDevelopingMap T x v`: the map from the cusps to the projective line with the
  homogeneous coordinates `v` has the coordinates `x` along the triangulation `T`.
-/

namespace Published2.Penner

open FareySet FareySet.IdealTriangulation Matrix

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {K : Type*} [Field K]

/-- The map from the cusps to the projective line over `K` that sends the cusp `c` to the point with
the homogeneous coordinates `v c` is a *developing map* of the ideal triangulation `T` with the
coordinates `x`.  The two ends of every lifted edge go to different points.  For every inner edge
`i` and every lift of it, the two lifted faces along the lift form a square with the vertices `v₁`,
`v₂`, `v₃`, `v₄`, counterclockwise, and the diagonal from `v₂` to `v₄`; the cross-ratio of the four
points is `x i`, where the points `-1`, `0`, `x`, `∞` in this order have the cross-ratio `x`.

See more: fock-goncharov-moduli-local-systems p.12 ; fock-goncharov-moduli-local-systems p.10
Convention: the projective line is that of the plane `K²`, the point `a / b` having the coordinates `(a, b)`; the representation of `G` for which the map is equivariant is not part of the data, because it is determined by the map, and it exists because the coordinates belong to the edges below. -/
def IsDevelopingMap (T : IdealTriangulation G p cusp ι) (x : {i : ι // T.IsInnerEdge i} → K)
    (v : C → Fin 2 → K) : Prop :=
  (∀ a b : C, T.IsEdge s(a, b) → det (of ![v a, v b]) ≠ 0) ∧
    ∀ (i : {i : ι // T.IsInnerEdge i}) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some i.1 →
        x i = det (of ![v v₂, v v₃]) * det (of ![v v₁, v v₄]) /
          (det (of ![v v₁, v v₂]) * det (of ![v v₃, v v₄]))

end Published2.Penner
