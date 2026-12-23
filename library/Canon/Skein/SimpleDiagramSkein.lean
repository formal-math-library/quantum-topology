/-
Simple skeins of the Kauffman bracket skein algebra of a surface: classes of simple diagrams.
-/
import Canon.Skein.CurveClass
import Canon.Surface.SmoothMulticurve

/-!
# Simple skeins: the classes of simple diagrams

A closed 1-submanifold `K` of an oriented surface `S`, that is, a union of finitely many
pairwise disjoint simple closed curves, stands in the thickened surface as a framed link: it is
placed at one height and framed vertically.  Its projection to `S` has no crossings.  An element
of the Kauffman bracket skein algebra of `S` is a *simple skein* when it is the class of such a
link none of whose components is homotopic to `0` in `S`.

## Main definition

* `Skein.IsSimpleDiagramSkein o R A x`: the element `x` of the skein algebra of the surface is a
  simple skein, the class of a simple diagram.
-/

open scoped Manifold ContDiff

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The element `x` of the skein algebra of the oriented surface `F`, over the commutative ring
`R` at the unit `A`, is a *simple skein*: it is represented by a compact 1-submanifold `C` of
`F` without boundary, which may be empty, placed at one height in the thickened surface and
framed vertically, such that no component of `C` is homotopic to `0` in `F`.  That is, `C` is a
smooth multicurve of `F` in the sense of `Surface.IsSmoothMulticurve`, the union of finitely
many pairwise disjoint smooth simple closed curves none of which bounds a disc, and `x` is the
class `Skein.curveClass o R A C` of the vertical band over `C`.  The projection of this framed
link to `F` is `C` itself, which has no crossings.  The empty multicurve gives the unit of the
skein algebra.

See more: bonahon-wong-quantum-traces p.38
See more: frohman-kb-structure p.4
Convention: the thickened surface is `F × ℝ` and the link over `C` is the vertical band around the height `0`, for `1/2` in the interval from 0 to 1; any Hausdorff smooth surface, with or without boundary, the curves in its interior; homotopic to `0` is said as bounding a disc; any commutative ring, unit `A`. -/
def IsSimpleDiagramSkein (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    (x : SkeinModule (thickenedOrientation o) R A) : Prop :=
  ∃ C : Set F, Surface.IsSmoothMulticurve C ∧ curveClass o R A C = x

end Skein
