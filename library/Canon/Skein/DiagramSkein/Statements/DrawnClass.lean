/-
The skein classes of the multicurves of a marked surface.
-/
import Canon.Skein.DiagramSkein
import Canon.Skein.DiagramSkein.Statements.DrawnLink
import Canon.Skein.MarkedSkeinModule

/-!
# The skein class of a multicurve

A multicurve of the marked surface `(F, B)` is regarded as an element of the Kauffman bracket skein
module of framed links: the class of the links that it represents, as a diagram without crossings.

## Main definition

* `MixedLemmas.Skein.IsSkeinClassOf x C`: the element `x` of the skein module is the class of a link
  represented by the multicurve `C`.
-/

open scoped Manifold ContDiff
open _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The element `x` of the Kauffman bracket skein module of the marked surface `(F, B)`, with `F`
oriented, is the **skein class** of the multicurve `C` of `(F, B)`, a diagram without crossings and
without contractible loops: `x` is the class of a link of `(F, B)` which is represented
(`MixedLemmas.Skein.IsDrawnBy`) by this diagram.  The surface need not be connected, nor `B` finite.
If `B` is finite, then there is at most one such element (`MixedLemmas.Skein.IsSkeinClassOf.unique`).
Every multicurve has one if, besides, the boundary components with marked points are circles.  The
skein module has the relations of the Kauffman bracket alone; its quotient by the links with an arc
parallel to the boundary, the reduced skein module, is another one.

See more: przytycki-sikora-skein-algebras-surfaces p.5
See more: abdiel-frohman-frobenius p.3
Convention: in the skein module itself, not in its reduced quotient, so arcs parallel to the boundary are not zero; a relation, as the diagram determines the link up to isotopy only; curves that represent no link, such as an arc with its ends before all marked points of a boundary line, have no skein class. -/
def IsSkeinClassOf {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {A : Rˣ}
    (x : MarkedSkeinModule o B R A) (C : Set F) : Prop :=
  ∃ (D : SurfaceDiagram B) (L : MarkedLink (𝓡∂ 2) B), D.carrier = C ∧ D.IsMulticurve ∧
    IsDrawnBy o L D ∧ MarkedSkeinModule.mk o R A L = x

end MixedLemmas.Skein
