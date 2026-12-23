/-
Open subsets of surfaces with marked points.
-/
import Canon.FactorizationHomology.MarkedPointSurface

/-!
# Restriction of marked surfaces to open subsets

An open subset of a surface with marked points is again such a surface: a surface with marked
points is stratified by the marked points and the rest, and open subsets of stratified spaces
inherit the stratification.

## Main definition

* `Published2.MarkedSurfaces.restrict S U`: the open subset `U` of the marked surface `S`, with
  the marked points of `S` that lie in `U`.
-/

universe u

open FactorizationHomology TopologicalSpace

noncomputable section

namespace Published2.MarkedSurfaces

/-- The **restriction** of the marked surface `S` to the open subset `U` of its points: the surface
`U`, with the orientation and the charts of `S`, whose marked points are those of `S` that lie
in `U`.  They are interior points of `U`, as they are interior points of `S`.

See more: standard notion (open subsets of surfaces with marked points)
See more: lurie-ha p.1439
See more: bzbj-quantum-character-varieties p.13 -/
def restrict (S : MarkedPointSurface.{u}) (U : Opens S.surface) : MarkedPointSurface.{u} where
  surface := S.surface.restrict U
  marks := S.marks.preimage (Subtype.val : U → S.surface) Subtype.val_injective.injOn
  not_isBoundaryPoint := fun p hp =>
    S.not_isBoundaryPoint (show U from p).1 (Finset.mem_preimage.1 hp)

end Published2.MarkedSurfaces
