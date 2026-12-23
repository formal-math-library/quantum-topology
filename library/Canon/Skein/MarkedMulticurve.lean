/-
Multicurves of a marked surface.
-/
import Canon.Skein.DiagramSkein

/-!
# Multicurves of a marked surface

A marked surface is a surface `F` together with a set `B` of marked points.  A multicurve in
`(F, B)`, in the sense of Przytycki and Sikora, is a finite collection of disjoint simple closed
curves and arcs in `F`: the arcs have their ends on the boundary of `F`, on components that carry
a marked point and away from the marked points, and no closed curve is contractible.  The empty
collection is a multicurve.

This file gives the type of the multicurves of a marked surface.  A multicurve is a link diagram
on the marked surface, in the sense of `Skein.SurfaceDiagram`, which is a multicurve in the sense
of `Skein.SurfaceDiagram.IsMulticurve`.

## Main definitions

* `Skein.Multicurve B`: the type of the multicurves in the marked surface `(F, B)`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- A **multicurve** in the marked surface `(F, B)`: a link diagram on `(F, B)` that has no
crossing and none of whose connected components is a contractible closed curve.  It is a finite
collection of curves in the surface `F`, each of them a closed curve or an arc with its two ends
on the boundary of `F`; no curve meets itself or another curve; the ends of the arcs are not
marked points and lie on boundary components that contain a marked point; and no closed curve is
contractible in `F`.  The curves are neither ordered nor oriented, and the empty collection is a
multicurve.

For a multicurve `C` the set `C.carrier` is the union of its curves.  Two multicurves `C` and
`C'` are isotopic when their diagrams are, `C.toSurfaceDiagram.IsotopicB C'.toSurfaceDiagram`: an
isotopy of `F` that fixes the marked points carries the one to the other; the classes of this
relation are the terms of `Skein.MulticurveClass B`.

The surface need not be connected or oriented, and `B` may be any set of points of `F`: the
marked points in the interior of `F` put no condition on a multicurve.

See more: przytycki-sikora-skein-algebras-surfaces p.5 -/
structure Multicurve {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (B : Set F) extends SurfaceDiagram B where
  /-- The diagram has no crossing, and none of its components is a contractible closed curve. -/
  isMulticurve : toSurfaceDiagram.IsMulticurve

end Skein
