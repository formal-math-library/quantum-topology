import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CompositePlane
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.InducedDiagram

/-!
# Morphisms of planes induced on composites

A diagram of centered bimodule functors and transformations induced on composites along a
1-morphism gives morphisms of the planes on `[1] × [2]` of the composites and icons between them,
with the planes of the three diagrams as faces and identities on the two sides.

## Main results

* `BraidedDualizability.BrTensModel.exists_inducedPlaneHom`: the morphisms and icons of planes.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v w

attribute [local instance] bimoduleCategory

namespace CentredCollage.Hom

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj}

/-- On the first side the morphism of planes of a morphism of centred collages is the identity. -/
theorem toPlaneHom_source (F : Hom M N) :
    HEq (F.toPlaneHom.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id)
      (PlaneHom.id (braidedPlane A Q)) :=
  PlaneHom.heq_of_heq M.toPlane_source N.toPlane_source (fun _ _ _ ↦ HEq.rfl)
    (fun {_ _ _} _ _ {_ _} _ _ _ _ _ hX hY ↦ by
      obtain rfl := eq_of_heq hX
      obtain rfl := eq_of_heq hY
      exact HEq.rfl)
    fun _ {_ _} _ ↦ HEq.rfl

/-- On the second side the morphism of planes of a morphism of centred collages is the identity. -/
theorem toPlaneHom_target (F : Hom M N) :
    HEq (F.toPlaneHom.restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id)
      (PlaneHom.id (braidedPlane A' Q)) :=
  PlaneHom.heq_of_heq M.toPlane_target N.toPlane_target (fun _ _ _ ↦ HEq.rfl)
    (fun {_ _ _} _ _ {_ _} _ _ _ _ _ hX hY ↦ by
      obtain rfl := eq_of_heq hX
      obtain rfl := eq_of_heq hY
      exact HEq.rfl)
    fun _ {_ _} _ ↦ HEq.rfl

/-- On the first side the icon of planes of an icon of centred collages is the identity. -/
theorem toPlaneHomFunctor_map_source {F G : Hom M N} (η : F ⟶ G) :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id).map
        (toPlaneHomFunctor.map η)) (𝟙 (PlaneHom.id (braidedPlane A Q))) :=
  PlaneHom.icon_heq_of_heq M.toPlane_source N.toPlane_source (toPlaneHom_source F)
    (toPlaneHom_source G) fun _ _ _ ↦ HEq.rfl

/-- On the second side the icon of planes of an icon of centred collages is the identity. -/
theorem toPlaneHomFunctor_map_target {F G : Hom M N} (η : F ⟶ G) :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id).map
        (toPlaneHomFunctor.map η)) (𝟙 (PlaneHom.id (braidedPlane A' Q))) :=
  PlaneHom.icon_heq_of_heq M.toPlane_target N.toPlane_target (toPlaneHom_target F)
    (toPlaneHom_target G) fun _ _ _ ↦ HEq.rfl

end CentredCollage.Hom

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D E : PrTensor.CentralAlg A B}
  {M M' : PrTensor.CenteredBimod C D} {N N' : PrTensor.CenteredBimod D E}
  {Q Q' : PrTensor.CenteredBimod C E} {c : PrTensor.CenteredBimod.Composite M N Q}
  {c' : PrTensor.CenteredBimod.Composite M' N' Q'}

section

variable (M M')

/-- Centered bimodule functors and transformations as morphisms and icons of planes. -/
abbrev centeredPlaneHomFunctor :=
  centeredHomFunctor M M' ⋙
    (CentredCollage.Hom.toPlaneHomFunctor (A := TensorCat.code (tens A.toTensCat))
      (A' := TensorCat.code (tens B.toTensCat)) (M := centeredCollage M) (N := centeredCollage M'))

end

/-- An induced diagram gives morphisms of the planes of the composites, one for each index, with
the three functors as faces and identities as sides, and for each arrow an icon, invertible on
degenerate boxes, with the three transformations as faces and identities on the sides. -/
theorem exists_inducedPlaneHom {J : Type w} [Category.{v} J] {Φ₁ : J ⥤ (M ⟶ M')}
    {Φ₂ : J ⥤ (N ⟶ N')} {Φ₃ : J ⥤ (Q ⟶ Q')}
    (h : PrTensor.BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ PrTensor.CenteredBimod.toHomFunctor M M')
      (Φ₂ ⋙ PrTensor.CenteredBimod.toHomFunctor N N')
      (Φ₃ ⋙ PrTensor.CenteredBimod.toHomFunctor Q Q')) :
    ∃ L : J → PlaneHom (compositePlane c) (compositePlane c'),
      (∀ j, HEq ((L j).restrict OrderHom.id (SimplexCategory.δ (2 : Fin 3)).toOrderHom)
            ((centeredPlaneHomFunctor M M').obj (Φ₁.obj j)) ∧
          HEq ((L j).restrict OrderHom.id (SimplexCategory.δ (0 : Fin 3)).toOrderHom)
            ((centeredPlaneHomFunctor N N').obj (Φ₂.obj j)) ∧
          HEq ((L j).restrict OrderHom.id (SimplexCategory.δ (1 : Fin 3)).toOrderHom)
            ((centeredPlaneHomFunctor Q Q').obj (Φ₃.obj j)) ∧
          HEq ((L j).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane A (Fin 3))) ∧
          HEq ((L j).restrict (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane B (Fin 3)))) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ v : L i ⟶ L j, PlaneHom.IsIsoDiag v ∧
        HEq ((PlaneHom.restrictFunctor OrderHom.id
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom).map v)
          ((centeredPlaneHomFunctor M M').map (Φ₁.map s)) ∧
        HEq ((PlaneHom.restrictFunctor OrderHom.id
            (SimplexCategory.δ (0 : Fin 3)).toOrderHom).map v)
          ((centeredPlaneHomFunctor N N').map (Φ₂.map s)) ∧
        HEq ((PlaneHom.restrictFunctor OrderHom.id
            (SimplexCategory.δ (1 : Fin 3)).toOrderHom).map v)
          ((centeredPlaneHomFunctor Q Q').map (Φ₃.map s)) ∧
        HEq ((PlaneHom.restrictFunctor (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).toOrderHom
            OrderHom.id).map v) (𝟙 (PlaneHom.id (objPlane A (Fin 3)))) ∧
        HEq ((PlaneHom.restrictFunctor (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).toOrderHom
            OrderHom.id).map v) (𝟙 (PlaneHom.id (objPlane B (Fin 3)))) := by
  obtain ⟨L, hL, hv⟩ := exists_inducedHom_diagram h
  let T := CentredCollage.Hom.toPlaneHomFunctor (A := TensorCat.code (tens A.toTensCat))
    (A' := TensorCat.code (tens B.toTensCat)) (M := compositeCollage c) (N := compositeCollage c')
  refine ⟨fun j ↦ T.obj (L j), fun j ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun {i j} s ↦ ?_⟩
  · exact (CentredCollage.Hom.toPlaneHom_restrict _ _).symm.trans
      (CentredCollage.Hom.toPlaneHom_heq (compositeCollage_first c) (compositeCollage_first c')
        (hL j).1)
  · exact (CentredCollage.Hom.toPlaneHom_restrict _ _).symm.trans
      (CentredCollage.Hom.toPlaneHom_heq (compositeCollage_second c) (compositeCollage_second c')
        (hL j).2.1)
  · exact (CentredCollage.Hom.toPlaneHom_restrict _ _).symm.trans
      (CentredCollage.Hom.toPlaneHom_heq (compositeCollage_composed c)
        (compositeCollage_composed c') (hL j).2.2)
  · exact CentredCollage.Hom.toPlaneHom_source (L j)
  · exact CentredCollage.Hom.toPlaneHom_target (L j)
  · obtain ⟨v, h₂, h₀, h₁, hi⟩ := hv s
    refine ⟨T.map v, CentredCollage.Hom.isIsoDiag_toPlaneHomFunctor v hi, ?_, ?_, ?_,
      CentredCollage.Hom.toPlaneHomFunctor_map_source v,
      CentredCollage.Hom.toPlaneHomFunctor_map_target v⟩
    · exact (CentredCollage.Hom.toPlaneHomFunctor_map_restrict _ v).symm.trans
        (CentredCollage.Hom.toPlaneHomFunctor_map_heq (compositeCollage_first c)
          (compositeCollage_first c') (hL i).1 (hL j).1 h₂)
    · exact (CentredCollage.Hom.toPlaneHomFunctor_map_restrict _ v).symm.trans
        (CentredCollage.Hom.toPlaneHomFunctor_map_heq (compositeCollage_second c)
          (compositeCollage_second c') (hL i).2.1 (hL j).2.1 h₀)
    · exact (CentredCollage.Hom.toPlaneHomFunctor_map_restrict _ v).symm.trans
        (CentredCollage.Hom.toPlaneHomFunctor_map_heq (compositeCollage_composed c)
          (compositeCollage_composed c') (hL i).2.2 (hL j).2.2 h₁)

end BraidedDualizability.BrTensModel

end
