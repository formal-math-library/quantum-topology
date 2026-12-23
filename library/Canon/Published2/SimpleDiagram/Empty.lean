import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# The empty simple diagram

A simple diagram on a surface is a link diagram without crossings none of whose loops bounds a
disc: a smooth multicurve, taken up to isotopy of the surface.  The diagram without any loop is
one of them, and the only one in its class.

## Main definitions

* `Published2.SimpleDiagram.empty F`: the empty simple diagram of the surface `F`.
-/

open scoped Manifold ContDiff

namespace Published2.SimpleDiagram

variable (F : Type*) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The **empty simple diagram** of the surface `F`: the isotopy class of the multicurve with no
loop at all.

See more: fkl-unicity p.11
Convention: simple diagrams are taken up to isotopy of the surface, as classes of smooth multicurves. -/
def empty : Surface.SmoothMulticurveClass F :=
  .mk ∅ Surface.isSmoothMulticurve_empty

end Published2.SimpleDiagram
