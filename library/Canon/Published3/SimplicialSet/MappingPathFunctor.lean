/-
The diagram of mapping path spaces of a natural transformation, as a functor.
-/
import Canon.Lemmas.Links3.SimplicialSet.MappingPathSpace

/-!
# The functor of mapping path spaces

The mapping path spaces of the components of a natural transformation of diagrams of simplicial sets
form a diagram of the same shape.

## Main definitions

* `Published3.mappingPathDiagram φ`: the diagram of the mapping path spaces of the components.
-/

universe u v w

open CategoryTheory SSet

namespace Published3

variable {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}} (φ : F ⟶ G)

/-- The diagram of mapping path spaces of a natural transformation `φ : F ⟶ G` of diagrams of
simplicial sets of the shape `J`: its value at an object `j` is the mapping path space of the map
`φ.app j : F.obj j ⟶ G.obj j`.

See more: standard textbooks -/
noncomputable def mappingPathDiagram : J ⥤ SSet.{u} where
  obj j := comma (φ.app j) (𝟙 (G.obj j))
  map a := MappingPathSpace.map (F.map a) (G.map a) (φ.naturality a).symm
  map_id j := by simpa using MappingPathSpace.map_id (f := φ.app j) (by simp)
  map_comp a b := by simp [MappingPathSpace.map_comp]

end Published3
