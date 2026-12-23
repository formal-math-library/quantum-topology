/-
Tests for the simplicially enriched Yoneda lemma.
-/
import Canon.Export.Higher.MappingSpacePostcomp.Sanity
import Canon.Published3.SimplicialSet.SimplicialYoneda

/-!
# Tests for `Published3.evalCorepresented`

* On vertices, that is on natural transformations, the isomorphism is the value at the identity of
  `j`; so the ordinary Yoneda lemma comes back.
* It is natural in the diagram and in the object.
* Example: the natural maps from the diagram corepresented by `j` to the one corepresented by `i`
  form the constant simplicial set of the morphisms from `i` to `j`.
-/

namespace Published3.EvalCorepresentedSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open SimplicialPresheaf SimplicialPresheaf.MappingSanity

variable {J : Type u} [SmallCategory J] {K : SSet.{u}}

/-- On a family of natural maps the isomorphism is the value at the identity. -/
theorem comp_hom (j : J) (Y : J ⥤ SSet.{u})
    (m : K ⟶ mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y) :
    m ≫ (evalCorepresented j Y).hom = lift (SSet.const (𝟙 j)) (𝟙 K) ≫ (homEquiv m).app j :=
  comp_lift_app m

/-- On a natural transformation the isomorphism is the value at the identity. -/
theorem hom_vertex (j : J) (Y : J ⥤ SSet.{u})
    (f : coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ Y) :
    (evalCorepresented j Y).hom.app _ (mappingSpaceVertexEquiv _ Y f) =
      (f.app j).app (op ⦋0⦌) (𝟙 j) :=
  congrArg (fun h ↦ h.app (op ⦋0⦌) (𝟙 _) (𝟙 j)) (enrichedHomπ_mappingSpaceVertexEquiv f j)

/-- The isomorphism is natural in the diagram. -/
theorem postcomp_hom (j : J) {Y Y' : J ⥤ SSet.{u}} (g : Y ⟶ Y') :
    Export.mappingSpacePostcomp _ g ≫ (evalCorepresented j Y').hom =
      (evalCorepresented j Y).hom ≫ g.app j := by
  have h : (homEquiv (Export.mappingSpacePostcomp (coyoneda.obj (op j) ⋙ Functor.const _)
      g)).app j = (homEquiv (𝟙 _)).app j ≫ g.app j := by
    change homObjEquiv _ _ _ (Export.mappingSpacePostcomp _ g ≫ _) =
      homObjEquiv _ _ _ (𝟙 _ ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} _ Y j) ≫ g.app j
    rw [Export.MappingSpacePostcompTest.postcomp_π, homObjEquiv_whiskerLeft, Category.id_comp]
  rw [comp_hom, h]
  rfl

/-- The isomorphism is natural in the object. -/
theorem precomp_hom {i j : J} (a : j ⟶ i) (Y : J ⥤ SSet.{u}) :
    mappingSpacePrecomp (Functor.whiskerRight (coyoneda.map a.op) (Functor.const _)) Y ≫
      (evalCorepresented i Y).hom = (evalCorepresented j Y).hom ≫ Y.map a := by
  have h := homEquiv_precomp (Functor.whiskerRight (coyoneda.map a.op) (Functor.const _))
    (𝟙 (mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y))
  rw [Category.id_comp] at h
  rw [comp_hom, h]
  ext U m
  let P := mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) Y
  let x : (((coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight P).obj j).obj U :=
    (𝟙 j, m)
  exact (congrArg (fun f : j ⟶ i ↦ ((homEquiv (𝟙 P)).app i).app U (f, m))
    ((Category.comp_id a).trans (Category.id_comp a).symm)).trans
      (congrArg (fun ψ ↦ ψ.app U x) ((homEquiv (𝟙 P)).naturality a))

/-- The natural maps from the diagram corepresented by `j` to the one corepresented by `i` are the
morphisms from `i` to `j`. -/
theorem nonempty_iso_const (i j : J) :
    Nonempty (mappingSpace (coyoneda.obj (op j) ⋙ Functor.const SimplexCategoryᵒᵖ)
      (coyoneda.obj (op i) ⋙ Functor.const SimplexCategoryᵒᵖ) ≅
        ((Functor.const SimplexCategoryᵒᵖ).obj (i ⟶ j) : SSet.{u})) :=
  ⟨evalCorepresented j _⟩

end Published3.EvalCorepresentedSanity
