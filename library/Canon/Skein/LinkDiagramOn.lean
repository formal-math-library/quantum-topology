/-
Link diagrams on a surface: four-valent graphs with a marked pair of opposite corners at each
vertex.
-/
import Canon.Skein.SurfaceDiagram

/-!
# Link diagrams on a surface

A link diagram on a surface `F`, also called a marked diagram on `F`, is a four-valent graph in
`F`, loops without vertices being allowed, together with one of the two pairs of opposite corners
at each vertex.  The marked pair says which of the two branches through the vertex passes over,
and it does so without an orientation of `F`.

Here the graph is a subset `K` of `F` and the marked pairs of corners are germs of subsets of `F`
at the points of `F`, as for the diagrams `Skein.SurfaceDiagram B` of a marked surface, which may
also contain arcs ending on the boundary; a link diagram on `F` is such a diagram without arcs.

## Main definition

* `Skein.IsLinkDiagram K m`: the subset `K` of the surface, with the marks `m`, is a link diagram.
-/

open scoped Manifold ContDiff Topology

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The subset `K` of the surface `F`, with the marks `m`, is a **link diagram on `F`** (a marked
diagram on `F`): `K` is a finite graph in `F` all of whose vertices have valence four, loops
without vertices being allowed, and `m` chooses at each vertex one of the two pairs of opposite
corners.

The surface `F` is a smooth manifold modelled on the closed half-plane, so that it may have a
boundary; it carries no orientation.  The graph `K` is compact, and every point `p` of `F` is of
one of three kinds.  Either `p` lies off the graph; or there are smooth local coordinates centred
at `p`, with values in the plane, in which the graph is the line where the second coordinate
vanishes (`p` lies inside an edge or on a loop without vertices); or there are such coordinates
in which the graph is the union of the two coordinate axes (`p` is a vertex, where two branches
cross transversally, so that four edge ends arrive at `p`) and the mark `m p` is the germ at `p`
of the union of the open first and third quadrants, the set where the product of the two
coordinates is positive: a pair of opposite corners.  In the first two cases the mark `m p` is
the germ of the empty set.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-skein-modules-handbook p.27
See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-skein-modules-handbook p.27
Convention: the graph is recorded as its underlying compact set, smooth in local coordinates, with transversal crossings as vertices; a pair of opposite corners is recorded as its germ at the vertex, and points that are not vertices carry the empty germ. -/
def IsLinkDiagram [IsManifold (𝓡∂ 2) ∞ F] (K : Set F) (m : (p : F) → Filter.Germ (𝓝 p) Prop) :
    Prop :=
  IsCompact K ∧ ∀ p : F,
    (p ∉ K ∧ m p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      SurfaceDiagram.IsSmoothChart (𝓡 2) e ∧ p ∈ e.source ∧ e p = 0 ∧
        (((∀ q ∈ e.source, (q ∈ K ↔ e q 1 = 0)) ∧
            m p = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 p) Prop)) ∨
          ((∀ q ∈ e.source, (q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
            m p = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop)))

end Skein
