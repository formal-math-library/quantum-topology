/-
Restrictions of the diagrams of level diagrams with one colour.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.ValueRestrictions
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.EndTransformations
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Members
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelBaseChange
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelDiagram

/-!
# Restrictions of the diagrams of level diagrams with one colour

A map `[a'] → [a]` includes the chains of elements of `[a']` in those of `[a]`.  Over the former,
the diagram of a level diagram with one colour is that of its restriction, and the transformation of
a morphism is that of the restriction of the morphism.

## Main results

* `BraidedDualizability.TensModel.restrictObj_chainPlaces`: the restriction of a diagram.
* `BraidedDualizability.TensModel.levelTrans_comp_restrictFunctor`: the restrictions of
  transformations.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Simplicial SSet InfinityCat PrTensor

namespace BraidedDualizability.TensModel

open ComparisonTheorems.TCPresentation (Diagrams chainShape valueTransComp valueTrans_id)
open ComparisonTheorems.TCPresentation.Diagrams (restrictObj restrictFunctor)
open ComparisonTheorems.TCPresentation.Points (Place chainPlaces)

variable {k : Type w} [Field k]

section

variable {m a : ℕ} {K : SSet.{w + 2}} (P : K ⟶ nerve (Place.{w + 2} m a))
  {L M O : LevelData k m (Fin (a + 1))}

/-- The transformation of a morphism of level diagrams keeps the indices. -/
theorem keepsIndices_levelTrans (G : LevelHom L M) : KeepsIndices ((levelTrans P L M).obj G) :=
  fun s i => congrArg (Option.map Fin.val) (congrFun (PrOp2.Chart.realization
    ((placeArrows L M (𝟙 (nerveEquiv (P.app _ s)))).obj G)).index_eq i)

/-- The transformation of a composite of morphisms of level diagrams is the composite of their
transformations. -/
def levelTransComp {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (e : F.comp G ≅ H) :
    (levelTrans P L M).obj F ≫ (levelTrans P M O).obj G ≅ (levelTrans P L O).obj H :=
  valueTransComp (levelFamilies k m a) P e

variable (L) in
/-- The transformation of an identity is the identity. -/
theorem levelTrans_id : (levelTrans P L L).obj (LevelHom.id L) = 𝟙 (levelDiagram P L) :=
  valueTrans_id (levelFamilies k m a) P L

end

section Restriction

variable {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)

/-- The families of categories of a level diagram are compatible with restriction. -/
theorem isBaseChange_levelFamilies {m m' : ℕ} (φ₀ : Canon.ColourMap m' m)
    (f₀ : Fin (a' + 1) →o Fin (a + 1)) : ComparisonTheorems.TCPresentation.IsBaseChange
      (levelFamilies.{w, u} k m a) (levelFamilies k m' a')
      (LevelData.restriction (levelColour φ₀) f₀) (Place.base φ₀ f₀) :=
  (isBaseChange_levelCharts φ₀ f₀).comp (PrOp2.Chart.realize k)

variable (L M : LevelData k 1 (Fin (a + 1)))

/-- The restriction of the diagram of a level diagram is the diagram of its restriction. -/
theorem restrictObj_chainPlaces :
    restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces.{u} a) L) =
      levelDiagram (chainPlaces a') (L.pullback (ColourMap.id 1) θ.toOrderHom) :=
  (isBaseChange_levelFamilies (Canon.ColourMap.id 1) θ.toOrderHom).restrictObj_valuesAt
    (Supplements.overFunctor_comp_chainPlaces θ) L

/-- The restrictions of the transformations of morphisms of level diagrams. -/
theorem exists_pullbackTrans :
    ∃ F : LevelHom (L.pullback (ColourMap.id 1) θ.toOrderHom)
        (M.pullback (ColourMap.id 1) θ.toOrderHom) ⥤
        (restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces.{u} a) L) ⟶
          restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces a) M)),
      F ≍ levelTrans (chainPlaces.{u} a') (L.pullback (ColourMap.id 1) θ.toOrderHom)
          (M.pullback (ColourMap.id 1) θ.toOrderHom) ∧
        levelTrans (chainPlaces a) L M ⋙
            restrictFunctor ((NDelta.overFunctor 1).map fun _ => θ) _ _ =
          LevelHom.pullbackFunctor (ColourMap.id 1) θ.toOrderHom ⋙ F :=
  (isBaseChange_levelFamilies (Canon.ColourMap.id 1) θ.toOrderHom).exists_restrictFunctor_eq
    (Supplements.overFunctor_comp_chainPlaces θ) L M

/-- The transformations between the restrictions of the diagrams of two level diagrams that the
morphisms between the restrictions of these give. -/
def pullbackTrans : LevelHom (L.pullback (ColourMap.id 1) θ.toOrderHom)
    (M.pullback (ColourMap.id 1) θ.toOrderHom) ⥤
      (restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces.{u} a) L) ⟶
        restrictObj ((NDelta.overFunctor 1).map fun _ => θ) (levelDiagram (chainPlaces a) M)) :=
  (exists_pullbackTrans θ L M).choose

/-- The transformations of morphisms of the restrictions are those between their diagrams. -/
theorem pullbackTrans_heq : pullbackTrans.{w, u} θ L M ≍
    levelTrans (chainPlaces.{u} a') (L.pullback (ColourMap.id 1) θ.toOrderHom)
      (M.pullback (ColourMap.id 1) θ.toOrderHom) :=
  (exists_pullbackTrans θ L M).choose_spec.1

/-- The restriction of the transformation that a morphism of level diagrams gives is that of its
restriction. -/
theorem levelTrans_comp_restrictFunctor :
    levelTrans (chainPlaces.{u} a) L M ⋙
        restrictFunctor ((NDelta.overFunctor 1).map fun _ => θ) _ _ =
      LevelHom.pullbackFunctor (ColourMap.id 1) θ.toOrderHom ⋙ pullbackTrans θ L M :=
  (exists_pullbackTrans θ L M).choose_spec.2

end Restriction

end BraidedDualizability.TensModel
