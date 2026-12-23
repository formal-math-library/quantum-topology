/-
Admissible closed ribbon graphs and their cutting presentations.
-/
import Canon.Lemmas.RibbonDiagram.Colours

/-!
# Cutting presentations of closed coloured ribbon graphs

Let `C` be a monoidal category with duals and let `I` be a class of its objects (in use: an ideal
of a ribbon category).  The renormalised invariants of Geer, Patureau-Mirand and Turaev are
defined for the closed `C`-coloured ribbon graphs that have an edge with a colour in `I`.  Such a
graph is cut open at a point of the edge; what is left is a graph with one end at the bottom and
one at the top, whose closure is the given graph.

Ribbon graphs are presented by diagrams `RibbonDiagramB`, and isotopy is
`RibbonDiagramB.IsotopicB`.

## Main definitions

* `Published3.RibbonGraph.IsAdmissibleDiagram I L`: some edge of `L` has a colour in `I`.
* `Published3.RibbonGraph.IsCuttingPresentation p T L`: the graph `T`, with one end `p` at the
  bottom and one at the top, is a cutting presentation of the closed graph `L`.
-/

universe v u

open CategoryTheory

namespace Published3

namespace RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closed `C`-coloured ribbon graph that the diagram `L` presents is **admissible** for the
class `I` of objects of `C`: at least one of its edges is coloured by an object of `I`.

See more: geer-patureau-virelizier-traces-ideals p.12
See more: rggpr-3-dimensional-tqfts p.20
Convention: `I` is any class of objects, in the sources an ideal; a graph is given by a diagram in elementary graphs, and a component without coupons counts as an edge. -/
def IsAdmissibleDiagram (I : ObjectProperty C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : Prop :=
  ∃ V ∈ RibbonDiagramB.strandColours L, I V

/-- The ribbon graph `T`, with one end at the bottom and one at the top, both the signed colour
`p = (V, ε)`, is a **cutting presentation** of the closed `C`-coloured ribbon graph `L`: the
closure of `T`, in which the two ends are joined by an arc beside `T`, is isotopic to `L`.  The
pair `p` is the section of the presentation: `L` is cut at a point of an edge coloured `V`, which
runs upwards there if `ε = +` and downwards if `ε = -`.

See more: geer-patureau-virelizier-traces-ideals p.12
See more: bcgp-non-semisimple-tqft p.7
See more: rggpr-3-dimensional-tqfts p.21
Convention: graphs are taken as diagrams in elementary graphs, with crossings, up to isotopy in space; the closing arc runs on the right of `T`. -/
def IsCuttingPresentation (p : C × Bool)
    (T : RibbonDiagramB C (FreeMonoidalCategory.of p) (FreeMonoidalCategory.of p))
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : Prop :=
  RibbonDiagramB.IsotopicB (RibbonDiagramB.closure T) L

end RibbonGraph

end Published3
