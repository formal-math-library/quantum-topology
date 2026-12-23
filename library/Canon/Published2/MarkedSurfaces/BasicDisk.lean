/-
The plane with and without a marked point.
-/
import Canon.FactorizationHomology.MarkedPointSurface

/-!
# The basic discs of marked surfaces

A surface with marked points is covered by discs that have at most one marked point.  Up to
isomorphism there are two such discs: the plane with its origin marked and the plane without
marked point.

## Main definition

* `Published2.MarkedSurfaces.basicDisk m`: the marked and the unmarked plane.
-/

universe u

open FactorizationHomology

noncomputable section

namespace Published2.MarkedSurfaces

/-- The **basic discs** of the oriented surfaces with marked points: the oriented plane whose only
marked point is the origin, when `m` is true, and the oriented plane without marked point, when `m`
is false.

See more: bzbj-quantum-character-varieties p.13
See more: ayala-francis-tanaka-stratified p.43
Convention: oriented discs of dimension two; the second source writes out the case of framed discs of dimension one. -/
def basicDisk (m : Bool) : MarkedPointSurface.{u} :=
  if m then MarkedPointSurface.markedPlane else MarkedPointSurface.plane

end Published2.MarkedSurfaces
