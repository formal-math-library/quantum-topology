/-
Tests for the functor of mapping path spaces.
-/
import Canon.Published3.SimplicialSet.MappingPathFunctor
import Canon.Published3.SimplicialSet.MappingPathSpace.Sanity

/-!
# Tests for `Published3.mappingPathDiagram`

* Maps into its value at `j` are the pairs of a map to `F j` and a cylinder in `G j` that starts at
  its image.
* A morphism of the shape sends a path to its image under `G`.
* Example: for the map that sends the point to an end of `Δ[1]` there are two paths.
-/

namespace Published3.MappingPathFunctorSanity

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite

variable {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}}

/-- Maps into the value at `j` are given by a unique pair of a map to `F j` and a cylinder. -/
theorem exists_bijective (φ : F ⟶ G) (j : J) (W : SSet.{u}) :
    ∃ f : {p : (W ⟶ F.obj j) × (W ⊗ Δ[1] ⟶ G.obj j) // ι₀ ≫ p.2 = p.1 ≫ φ.app j} →
      (W ⟶ (mappingPathDiagram φ).obj j), Function.Bijective f :=
  ⟨_, MappingPathSpaceSanity.bijective_ofCylinder (φ.app j)⟩

/-- A morphism of the shape sends a path of the diagram to its image under `G`. -/
theorem commaCylinder_comp_map (φ : F ⟶ G) {i j : J} (a : i ⟶ j) {W : SSet.{u}}
    (g : W ⟶ (mappingPathDiagram φ).obj i) :
    commaCylinder (g ≫ (mappingPathDiagram φ).map a : W ⟶ comma (φ.app j) (𝟙 (G.obj j))) =
      commaCylinder (g : W ⟶ comma (φ.app i) (𝟙 (G.obj i))) ≫ G.map a :=
  MappingPathSpace.commaCylinder_comp_map _ _ (φ.naturality a).symm g

/-- The map that sends the point to the end `0` of `Δ[1]` has two paths. -/
theorem nontrivial_vertices (j : J) : Nontrivial (((mappingPathDiagram ((Functor.const J).map
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj j) _⦋0⦌) := by
  have h (i : Fin 2) := MappingPathSpace.exists_vertex
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (stdSimplex.obj₀Equiv.symm 0)
    (stdSimplex.edge 1 0 i (Fin.zero_le _))
    (SSet.stdSimplex.ext _ _ fun (j : Fin 1) ↦ by fin_cases j; rfl)
  obtain ⟨v, -, hv⟩ := h 0
  obtain ⟨w, -, hw⟩ := h 1
  refine ⟨v, w, fun hvw ↦ ?_⟩
  have := hv.symm.trans ((congrArg _ hvw).trans hw)
  exact absurd (congrArg (fun z ↦ stdSimplex.asOrderHom z 0) this) (by decide)

end Published3.MappingPathFunctorSanity
