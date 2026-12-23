/-
The set `B^d(F)` of a surface, its members taken up to isotopy of the surface.
-/
import Canon.Skein.DiagramSkein

/-!
# The set `B^d(F)`, as a set of isotopy classes of link diagrams

Przytycki's set `B^d(F)` of a surface `F` consists of the link diagrams on `F` that have no
vertex and no trivial component, the empty diagram among them.  It is used as the set of the
links in `F` without trivial components, with the framing forgotten, and these are taken up to
isotopy: the classes of the members form a basis of the skein space of diagrams.  Here the set is
given in that form, as a set of isotopy classes of link diagrams.

## Main definition

* `Skein.basicDiagramClasses F`: the set `B^d(F)`, a set of isotopy classes of link diagrams on
  the surface `F`.
-/

open scoped Manifold ContDiff

namespace Skein

/-- The set `B^d(F)` of the surface `F`, its members taken up to isotopy of `F`: the set of the
isotopy classes of the link diagrams on `F` that have no vertex and no trivial component.

A link diagram on `F` is a link diagram of the surface `F` without marked points, a term of
`Skein.SurfaceDiagram (∅ : Set F)`: a four-valent graph in `F`, loops without vertices being
allowed, with a marked corner at each vertex; as no point of `F` is marked, no arc of the diagram
ends on the boundary.  Two diagrams have the same class when an isotopy of `F` carries one to
the other.  A class belongs to `B^d(F)` when it is the class of a diagram that has no crossing
and none of whose connected components is a contractible loop, the image of an embedding of the
circle that is homotopic in `F` to a constant map.  The class of the empty diagram belongs to
`B^d(F)`.

The surface `F` is a smooth surface, with or without boundary, and carries no orientation: it
may be orientable or not.

See more: przytycki-skein-modules-handbook p.27
See more: przytycki-fundamentals-kbsm p.9
Convention: the members are isotopy classes of link diagrams, for the isotopies of the surface F; a link diagram on F is a diagram of the surface without marked points, so it has closed curves only; a component is trivial when it is an embedded circle homotopic in F to a constant map. -/
def basicDiagramClasses (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] : Set (DiagramClass (∅ : Set F)) :=
  {c | ∃ D : SurfaceDiagram (∅ : Set F), D.IsMulticurve ∧ Quot.mk SurfaceDiagram.IsotopicB D = c}

end Skein
