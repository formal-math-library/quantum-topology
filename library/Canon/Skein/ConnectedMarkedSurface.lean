/-
Connected marked surfaces: the marked surfaces of Przytycki and Sikora.
-/
import Canon.Skein.MarkedSurface

/-!
# Connected marked surfaces

Przytycki and Sikora call a marked surface a pair `(F, B)` of a connected oriented surface `F`
and a finite set `B` of points of its boundary.  The structure `Skein.MarkedSurface F B` does not
ask for connectedness; here it is asked for.

## Main definitions

* `Skein.ConnectedMarkedSurface F B`: the structure of a marked surface on the connected surface
  `F` with the set `B` of marked points.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **marked surface** `(F, B)` in the sense of Przytycki and Sikora: a surface `F` that is
connected and oriented, with or without boundary, together with a finite set `B` of points of the
boundary of `F`, the marked points.  It is a marked surface `Skein.MarkedSurface F B`, that is an
orientation of `F` with `B` finite and contained in the boundary, on a surface that is connected;
in particular `F` is not empty.  The boundary of `F` may be empty, and then `B` is empty.

See more: przytycki-sikora-skein-algebras-surfaces p.1 -/
structure ConnectedMarkedSurface (F : Type*) [TopologicalSpace F] [T2Space F]
    [SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (B : Set F) extends MarkedSurface F B where
  /-- The surface is connected. -/
  connected : ConnectedSpace F

end Skein
