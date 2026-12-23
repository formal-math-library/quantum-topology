import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentredToCentral
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.OnePlane
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.RelativeEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.PlaneExhaustion
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneHom

/-!
# Edges between two objects are central algebras

A plane on an edge and a point between the planes of two braided tensor categories is that of a
centred collage, relative to its ends, and hence equivalent, relative to its ends, to that of a
central algebra.

## Main results

* `BraidedDualizability.BrTensModel.exists_planeHom_onePlane`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial Canon.Bridge.PrTensorCells

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

namespace CentredCollage

variable {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : CentredCollage k Q A.Obj A'.Obj}

/-- The morphism of planes of a morphism of centred collages is the identity at the source. -/
theorem Hom.toPlaneHom_δ_source (F : Hom M N) :
    HEq (F.toPlaneHom.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
      (PlaneHom.id (braidedPlane A Q)) := by
  rw [SimplexCategory.δ_one_eq_const]
  exact heq_of_eq rfl

/-- The morphism of planes of a morphism of centred collages is the identity at the target. -/
theorem Hom.toPlaneHom_δ_target (F : Hom M N) :
    HEq (F.toPlaneHom.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
      (PlaneHom.id (braidedPlane A' Q)) := by
  rw [SimplexCategory.δ_zero_eq_const]
  exact heq_of_eq rfl

/-- A morphism of planes of centred collages is an equivalence on every box as soon as the
morphism of collages is one on every cell. -/
theorem Hom.isEquivalence_toPlaneHom (F : Hom M N)
    (hF : ∀ p q g, (F.hom.app p q g).IsEquivalence) (p q : Q) (g : p ≤ q) (i j : Fin 2)
    (h : i ≤ j) : ((F.toPlaneHom.row p q g).app i j h).IsEquivalence := by
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
  exacts [inferInstanceAs (𝟭 A.Obj).IsEquivalence, hF p q g,
    inferInstanceAs (𝟭 A'.Obj).IsEquivalence]

end CentredCollage

/-- A plane on an edge between the planes of two braided tensor categories that receives an
equivalence, the identity at both ends, from the plane of a centred collage is joined to the plane
of a central algebra by an equivalence that is the identity at both ends. -/
theorem exists_planeHom_onePlane_of_centred {X Y : PrTensor.BrTensCat k}
    (A : Plane k (Fin 2) (Fin 1)) (M : CentredCollage k (Fin 1) (BrCode X) (BrCode Y))
    (H : PlaneHom M.toPlane A) (hH : ∀ p q g i j h, ((H.row p q g).app i j h).IsEquivalence)
    (hl : A.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id = objPlane X (Fin 1))
    (hr : A.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id = objPlane Y (Fin 1))
    (hHl : HEq (H.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
      (PlaneHom.id (objPlane X (Fin 1))))
    (hHr : HEq (H.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
      (PlaneHom.id (objPlane Y (Fin 1)))) :
    ∃ (C : PrTensor.CentralAlg X Y) (F : PlaneHom A (onePlane C)),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
        HEq (F.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane X (Fin 1))) ∧
          HEq (F.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane Y (Fin 1))) := by
  obtain ⟨C, K, hK⟩ := exists_centredHom_centralCollage M
  have hG := K.isEquivalence_toPlaneHom hK
  obtain ⟨F, hF, he⟩ := H.exists_relative_equivalence (R := Fin 1) (ι := Fin 2) K.toPlaneHom
    (fun t ↦ ((SimplexCategory.δ t).toOrderHom : Fin 1 →o Fin 2))
    (by decide) ![objPlane Y (Fin 1), objPlane X (Fin 1)]
    (fun t ↦ by
      fin_cases t
      · change M.toPlane.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id = _
        rw [SimplexCategory.δ_zero_eq_const]
        rfl
      · change M.toPlane.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id = _
        rw [SimplexCategory.δ_one_eq_const]
        rfl)
    (fun t ↦ by fin_cases t; exacts [hr, hl])
    (fun t ↦ by fin_cases t; exacts [onePlane_target C, onePlane_source C])
    (fun t ↦ by fin_cases t; exacts [hHr, hHl])
    (fun t ↦ by fin_cases t; exacts [K.toPlaneHom_δ_target, K.toPlaneHom_δ_source])
  exact ⟨C, F, hF, he 1, he 0⟩

/-- Every plane on an edge and a point between the planes of two braided tensor categories is
joined to the plane of a central algebra by an equivalence that is the identity at both ends. -/
theorem exists_planeHom_onePlane {X Y : PrTensor.BrTensCat k} (A : Plane k (Fin 2) (Fin 1))
    (hl : A.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id = objPlane X (Fin 1))
    (hr : A.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id = objPlane Y (Fin 1)) :
    ∃ (C : PrTensor.CentralAlg X Y) (F : PlaneHom A (onePlane C)),
      (∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence) ∧
        HEq (F.restrict (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane X (Fin 1))) ∧
          HEq (F.restrict (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id)
            (PlaneHom.id (objPlane Y (Fin 1))) := by
  obtain ⟨M, H, -, hH, hHl, hHr⟩ := A.exists_centred_of_sides hl hr
  exact exists_planeHom_onePlane_of_centred A M H hH hl hr hHl hHr

end BraidedDualizability.BrTensModel

end
