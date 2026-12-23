/-
The set `B^d(F)` of the link diagrams on a surface without vertices and without trivial
components.
-/
import Canon.Skein.DiagramSkein

/-!
# Link diagrams without vertices and without trivial components

For a surface `F`, Przytycki's set `B^d(F)` consists of the link diagrams on `F` that have no
vertex and no trivial component, the empty diagram among them.  Such a diagram is a collection
of disjoint simple closed curves in `F`, none of them contractible in `F`: a link in `F` without
trivial components, with the framing forgotten.  The classes of these diagrams form a basis of
the skein space of diagrams of `F`.

## Main definition

* `Skein.basicDiagrams F`: the set `B^d(F)`, a set of link diagrams on the surface `F`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- The set `B^d(F)` of the surface `F`: the set of the link diagrams on `F` that have no vertex
and no trivial component.

A link diagram on `F` is a link diagram of the surface `F` without marked points, a term of
`Skein.SurfaceDiagram (∅ : Set F)`: a four-valent graph in `F`, loops without vertices being
allowed, with a marked corner at each vertex; as no point of `F` is marked, no arc of the diagram
ends on the boundary.  The diagram belongs to `B^d(F)` when it has no crossing and none of its
connected components is a contractible loop, the image of an embedding of the circle that is
homotopic in `F` to a constant map.  The empty diagram belongs to `B^d(F)`.

The surface `F` is a smooth surface, with or without boundary, and carries no orientation: it
may be orientable or not.  The members of the set are diagrams, not classes of diagrams.

See more: przytycki-skein-modules-handbook p.27
See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-skein-modules-handbook p.27
See more: przytycki-fundamentals-kbsm p.9
Convention: a link diagram on F is a diagram of the surface without marked points, so it has closed curves only; a component is trivial when it is an embedded circle homotopic in F to a constant map. -/
def basicDiagrams (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] : Set (SurfaceDiagram (∅ : Set F)) :=
  {D | D.IsMulticurve}

end Skein
