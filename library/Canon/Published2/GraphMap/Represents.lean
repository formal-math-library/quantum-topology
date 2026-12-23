/-
Maps of graphs that represent mapping classes.
-/
import Canon.Published2.GraphRealization.Map
import Canon.Published2.GraphRealization.Thickening
import Canon.Surface.Homeotopy

/-!
# Maps of graphs that represent mapping classes

A surface with punctures contains a graph as a spine, onto which it retracts by a deformation.  So a
homeomorphism of the surface gives a map of the graph to itself, up to homotopy, and this map can be
taken to be a map of graphs.

## Main definition

* `Published2.GraphMap.Represents f e c`: the map of graphs `f` represents the mapping class `c`,
  where the homeomorphism `e` makes the graph a spine of the surface.
-/

namespace Published2.GraphMap

/-- Let the surface `S` with punctures be the surface of a fat graph `Γ`, by a homeomorphism `e`, so
that `Γ` is a spine of `S`.  The map `f` of the graph `Γ` to itself **represents** the mapping class
`c` of `S`: for some homeomorphism `φ` in the class `c`, the map `f` is homotopic in `S` to the
restriction of `φ` to the graph.

See more: Fehrenbach and Los, Roots, symmetries and conjugacy of pseudo-Anosov mapping classes,
arXiv:0710.2043, Section 2.1.1 (after Bestvina and Handel, 1995)
Convention: punctures are not points of `S`; only the position of the graph in `S` matters and not the cyclic orders of `Γ`, so `e` may reverse the orientation. -/
def Represents {V L : Type*} {Γ : FatGraph V L} (f : GraphMap Γ.toLinkGraph Γ.toLinkGraph)
    {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] (e : FatGraph.Thickening Γ ≃ₜ S) {o : Manifold.Orientation I S}
    (c : Surface.HomeoMod o (∅ : Set S)) : Prop :=
  ∃ φ : Surface.homeoGroup o (∅ : Set S), Surface.HomeoMod.mk φ = c ∧
    ((e : C(FatGraph.Thickening Γ, S)).comp ((FatGraph.spine Γ).comp f.realize)).Homotopic
      ((φ.1 : C(S, S)).comp ((e : C(FatGraph.Thickening Γ, S)).comp (FatGraph.spine Γ)))

end Published2.GraphMap
