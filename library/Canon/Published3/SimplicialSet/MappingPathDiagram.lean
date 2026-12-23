/-
The starts and the ends of the diagram of mapping path spaces of a natural transformation.
-/
import Canon.Published3.SimplicialSet.MappingPathFunctor

/-!
# Starts and ends in the diagram of mapping path spaces

A natural transformation `φ : F ⟶ G` of diagrams of simplicial sets factors through the diagram of
the mapping path spaces of its components.

## Main definitions

* `Published3.mappingPathDiagram.start φ`: the natural transformation to `F` that takes the starts.
* `Published3.mappingPathDiagram.finish φ`: the natural transformation to `G` that takes the ends.
-/

universe u v w

open CategoryTheory SSet

namespace Published3

variable {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)

/-- The natural transformation from the diagram of mapping path spaces of `φ : F ⟶ G` to `F` that
takes the start of every path. -/
noncomputable def mappingPathDiagram.start : mappingPathDiagram φ ⟶ F where
  app j := MappingPathSpace.start (φ.app j)
  naturality _ _ a := MappingPathSpace.map_start _ _ (φ.naturality a).symm

/-- The natural transformation from the diagram of mapping path spaces of `φ : F ⟶ G` to `G` that
takes the end of every path.

See more: standard textbooks -/
noncomputable def mappingPathDiagram.finish : mappingPathDiagram φ ⟶ G where
  app j := MappingPathSpace.finish (φ.app j)
  naturality _ _ a := MappingPathSpace.map_finish _ _ (φ.naturality a).symm

end Published3
