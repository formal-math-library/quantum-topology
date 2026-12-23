/-
The connected components of a normal surface.
-/
import Canon.ThreeDIndex.NormalSurface

/-!
# The components of a normal surface

## Main definitions

* `Published3.NormalSurface.Component S`: the connected components of the normal surface `S`.
-/

namespace Published3.NormalSurface

open TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The **connected components** of a normal surface, which may have more than one: its normal
discs, two of them lying in the same component when a chain of discs joins them in which each disc
meets the next along an arc in a face.

See more: hass-lagarias-pippenger-complexity p.11; lackenby-algorithms-3-manifold-theory p.21
Convention: a closed normal surface given by its normal coordinates, up to normal isotopy; the second source joins the points on the edges by normal arcs, which gives the same components. -/
def Component (S : T.NormalSurface) : Type :=
  Quot fun x y : {x : GluedTetrahedra.NormalSurface.Disc T // S.HasDisc x} => S.DiscLink x.1 y.1

end Published3.NormalSurface
