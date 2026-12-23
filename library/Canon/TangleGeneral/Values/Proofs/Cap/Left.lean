import Canon.TangleGeneral.Values.Proofs.Cap.Squares
import Canon.TangleGeneral.Values.Proofs.Cap.Transport

/-!
# Universal caps of a complete plane are determined by their left sides

In a complete plane with adjointable edges, restriction to the left sides is a weak equivalence
from the components of universal caps onto their image.  The statement for symmetric monoidal
targets is carried to the plane through the adjoined target.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_componentsImage_capClasses`: **uniqueness of universal
  caps.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (pairCorner cornerLeft)
open CobordismGeneral.Values (componentsImage)
open Canon (mapSpace componentsSubcomplex componentsLift)

noncomputable section

namespace TangleGeneral.Values

variable {Y : NUpleSimplicialSpace.{0} 2}

/-- Universal caps of the value at `⟨1⟩` of the adjoined model on adjointable morphisms are
determined by their left sides. -/
theorem isWeakEquivalence_componentsImage_image_adjointableCapClasses
    (hc : IsCompleteNFoldSegal Y) (x : Y.Obj) :
    Canon.IsWeakEquivalence (componentsImage
      (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) (adjoinedModel Y))
      (SSet.mapπ₀ (shapeRestrict pairCorner (CobordismLow.Local.model (adjoined Y))) ''
        adjointableCapClasses (isSymmetricMonoidalComplete_adjoined hc x))) := by
  have hC := isSymmetricMonoidalComplete_adjoined hc x
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hW : Canon.IsInjectivelyFibrant (atLabels 1 2 ⋙ CobordismLow.Local.model (adjoined Y)) :=
    isInjectivelyFibrant_adjoinedModel hc x
  have := CobordismLow.Local.kanComplex_mapSpace_model hT
    (CobordismLow.Local.part pairCorner).toDiagram
  have := CobordismLow.Local.kanComplex_mapSpace_model hT
    (CobordismLow.Local.part cornerLeft).toDiagram
  have := mapSpace.kanComplex hW (X := (shape cornerLeft).toDiagram)
  have := mapSpace.kanComplex hW (X := (shape pairCorner).toDiagram)
  have := mapSpace.fibration_precomp (shapeMap cornerLeft_le_pairCorner) hW
  have ha := isWeakEquivalence_shapeRestrict_adjoined hc x pairCorner
  exact isWeakEquivalence_componentsImage_of_weakEquivalence
    (precomp_shapeRestrict cornerLeft_le_pairCorner _) ha
    (isWeakEquivalence_shapeRestrict_adjoined hc x cornerLeft)
    (Set.preimage_image_eq _ ha.bijective_mapπ₀.1).symm
    (isWeakEquivalence_adjointableCapClasses hC)

/-- **Uniqueness of universal caps.**  In a complete plane with adjointable edges, restriction to
the left sides is a weak equivalence from the components of universal caps onto their image. -/
theorem isWeakEquivalence_componentsImage_capClasses (hY : IsPlane Y)
    (hc : IsCompleteNFoldSegal Y)
    (hadj : ∀ f, IsAdjointable (Y.cells 1) f) :
    Canon.IsWeakEquivalence
      (componentsImage (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y)
        (capClasses hY)) := by
  have := mapSpace.kanComplex hY.fibrant (X := (shape cornerLeft).toDiagram)
  have := mapSpace.kanComplex hY.fibrant (X := (shape pairCorner).toDiagram)
  rcases isEmpty_or_nonempty Y.Obj with he | ⟨⟨x⟩⟩
  · have hcl : IsEmpty ((mapSpace (shape pairCorner).toDiagram Y) _⦋0⦌) :=
      ⟨fun y => he.false
        ((Y.map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
            op (CobordismLow.DimensionTwo.DualPart.cellIndex 0 0) ⟶ op (zeroIndex 2))).app (op ⦋0⦌)
          (faceValue y (pairMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
              (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1))
            (pairFace_mem_corner (by decide) (by decide) (Or.inr (by decide)))))⟩
    have hπ : IsEmpty (SSet.π₀ (mapSpace (shape pairCorner).toDiagram Y)) :=
      ⟨fun c => (SSet.π₀.mk_surjective c).elim fun y _ => hcl.false y⟩
    have : ∀ l, IsIso ((componentsImage (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y)
        (capClasses hY)).app l) := fun l =>
      (isIso_iff_bijective _).2 ⟨fun a => (hπ.false (SSet.π₀.mk ((mapSpace _ Y).map
        (SimplexCategory.const ⦋0⦌ l.unop 0).op a.1))).elim, fun b => by
        obtain ⟨c, -⟩ := b.2 0
        exact (hπ.false c).elim⟩
    have := NatIso.isIso_of_isIso_app
      (componentsImage (mapSpace.precomp (shapeMap cornerLeft_le_pairCorner) Y) (capClasses hY))
    exact Canon.IsWeakEquivalence.of_isIso _
  have hW := isInjectivelyFibrant_adjoinedModel hc x
  have := mapSpace.kanComplex hW (X := (shape cornerLeft).toDiagram)
  have := mapSpace.fibration_precomp (shapeMap cornerLeft_le_pairCorner) hW
  rw [capClasses_eq_preimage_adjointableCapClasses hY hc x hadj]
  exact isWeakEquivalence_componentsImage_of_cartesian
    (mapSpace_precomp_postcomp (shapeMap cornerLeft_le_pairCorner) (adjoinedModelMap Y)).symm
    (isWeakEquivalence_gap_adjoinedModel hY hc x) _
    (isWeakEquivalence_componentsImage_image_adjointableCapClasses hc x)

end TangleGeneral.Values
