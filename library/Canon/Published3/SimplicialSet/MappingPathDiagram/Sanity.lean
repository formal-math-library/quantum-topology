/-
Tests for the diagram of mapping path spaces of a natural transformation.
-/
import Canon.Published3.SimplicialSet.MappingPathDiagram
import Canon.Published3.SimplicialSet.MappingPathSpace.Sanity

/-!
# Tests for `Published3.mappingPathDiagram`

* The transformation `φ : F ⟶ G` is the composite of the constant paths, a section of the starts,
  and the ends; the starts are a homotopy equivalence at every object.
* At every object, a vertex and an edge of `G` out of its image are a vertex of the diagram, with
  this start and end.
* A morphism of the shape sends a path to its image under `G`.
* Example: the diagram of the identity of a constant diagram at `Δ[1]` has a vertex that starts at
  one end and ends at the other.
-/

namespace Published3.MappingPathDiagramSanity

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

variable {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}}

/-- The constant paths are a section of the starts, and `φ` is their composite with the ends. -/
theorem exists_section (φ : F ⟶ G) : ∃ c : F ⟶ mappingPathDiagram φ,
    c ≫ mappingPathDiagram.start φ = 𝟙 F ∧ c ≫ mappingPathDiagram.finish φ = φ := by
  refine ⟨⟨fun j ↦ MappingPathSpace.constPath (φ.app j), fun i j a ↦
    (MappingPathSpace.constPath_map _ _ (φ.naturality a).symm).symm⟩, ?_, ?_⟩ <;> ext j : 2
  · exact MappingPathSpace.constPath_start (φ.app j)
  · exact MappingPathSpace.constPath_finish (φ.app j)

/-- The starts are a homotopy equivalence at every object. -/
theorem isHomotopyEquivalence_start_app (φ : F ⟶ G) (j : J) :
    InfinityFoundations.IsHomotopyEquivalence ((mappingPathDiagram.start φ).app j) :=
  MappingPathSpaceSanity.isHomotopyEquivalence_start (φ.app j)

/-- A vertex of `F` at `j` and an edge of `G` at `j` out of its image are a vertex of the diagram,
with this start and the target of the edge as end. -/
theorem exists_vertex (φ : F ⟶ G) (j : J) (x : (F.obj j) _⦋0⦌) (e : (G.obj j) _⦋1⦌)
    (hx : (G.obj j).δ 1 e = (φ.app j).app _ x) :
    ∃ v, ((mappingPathDiagram.start φ).app j).app (op ⦋0⦌) v = x ∧
      ((mappingPathDiagram.finish φ).app j).app (op ⦋0⦌) v = (G.obj j).δ 0 e :=
  MappingPathSpace.exists_vertex _ _ _ hx

/-- A morphism of the shape sends a path of the diagram to its image under `G`. -/
theorem commaCylinder_comp_map (φ : F ⟶ G) {i j : J} (a : i ⟶ j) {W : SSet.{u}}
    (g : W ⟶ (mappingPathDiagram φ).obj i) :
    commaCylinder (g ≫ (mappingPathDiagram φ).map a : W ⟶ comma (φ.app j) (𝟙 (G.obj j))) =
      commaCylinder (g : W ⟶ comma (φ.app i) (𝟙 (G.obj i))) ≫ G.map a :=
  MappingPathSpace.commaCylinder_comp_map _ _ (φ.naturality a).symm g

/-- The diagram of the identity of the constant diagram at `Δ[1]` has at every object a vertex that
starts at `0` and ends at `1`. -/
theorem exists_vertex_const (j : J) :
    ∃ v, ((mappingPathDiagram.start (𝟙 ((Functor.const J).obj (Δ[1] : SSet.{u})))).app j).app
        (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 0 ∧
      ((mappingPathDiagram.finish (𝟙 ((Functor.const J).obj (Δ[1] : SSet.{u})))).app j).app
        (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm 1 := by
  obtain ⟨v, h₀, h₁⟩ := exists_vertex (𝟙 ((Functor.const J).obj (Δ[1] : SSet.{u}))) j
    (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.edge 1 0 1 (Fin.zero_le _))
    (SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ by fin_cases j; rfl)
  exact ⟨v, h₀, h₁.trans (SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ by fin_cases j; rfl)⟩

end Published3.MappingPathDiagramSanity
