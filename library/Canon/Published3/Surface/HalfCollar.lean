/-
Collars on one side of a closed curve.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Half collars of closed curves

A simple closed curve on a surface has an annulus on each of its sides that ends on it, if the
surface is orientable near the curve.  Such an annulus is a collar of the curve as a boundary circle
of the region on that side, and half of a two-sided collar.

## Main definitions

* `Published3.IsHalfCollar γ F c`: the map `c` of the annulus `S¹ × [0, 1]` is a half collar of the
  closed curve `γ` on the side of `F`.
-/

namespace Published3

/-- The map `c` of the annulus `S¹ × [0, 1]` into the space `X`, in practice a surface, is a **half
collar** of the closed curve `γ` on the side of the set `F`: an embedding that runs along the curve
at height `0` and lies in `F` at positive heights, while the curve itself does not meet `F`, and for
which the open annulus `S¹ × (0, 1)` has an open image.

If `F` and the curve form a surface with the curve as a boundary circle, it is a collar of this
circle, whose end at height `1` may lie on another boundary circle.  The set `F` may also have
points on the other side of the curve, where the annulus does not go.

See more: fnop-foundations-four-manifolds p.14
Convention: the source has a collar of boundary components of a manifold, here it is one of a closed curve in a space, on one side of the curve; that the open annulus has an open image takes the place of local flatness; the end at height `1` may meet the rest of the boundary, which the source excludes. -/
structure IsHalfCollar {X : Type*} [TopologicalSpace X] (γ : Circle → X) (F : Set X)
    (c : Circle × unitInterval → X) : Prop where
  /-- The annulus is embedded. -/
  isEmbedding : Topology.IsEmbedding c
  /-- At height `0` it runs along the curve. -/
  apply_zero : ∀ z, c (z, 0) = γ z
  /-- The curve does not meet the side. -/
  notMem : ∀ z, γ z ∉ F
  /-- At positive heights the annulus lies in the side. -/
  mem : ∀ z t, 0 < t → c (z, t) ∈ F
  /-- The open annulus has an open image. -/
  isOpen_image : IsOpen (c '' {p | 0 < p.2 ∧ p.2 < 1})

end Published3
