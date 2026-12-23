import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneFaces
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingPlaneHom

/-!
# Faces of morphisms of planes of pairings

The three faces of the morphism of planes of a morphism of pairings are those of its three
morphisms of centred collages, and likewise for icons. The morphism of planes of an identity is
the identity.

## Main results

* `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHom_first`,
  `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHom_second`,
  `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHom_composed`: the faces.
* `BraidedDualizability.BrTensModel.CentredPairing.Hom.toPlaneHom_id`: identities.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

variable {A₁ A₂ A₃ : PrCode k}
  [MonoidalCategory A₁.Obj] [BraidedCategory A₁.Obj] [MonoidalPreadditive A₁.Obj]
  [MonoidalLinear k A₁.Obj] [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₁.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₂.Obj] [BraidedCategory A₂.Obj] [MonoidalPreadditive A₂.Obj]
  [MonoidalLinear k A₂.Obj] [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₂.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A₃.Obj] [BraidedCategory A₃.Obj] [MonoidalPreadditive A₃.Obj]
  [MonoidalLinear k A₃.Obj] [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A₃.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {X X' : CentredCollage k Q A₁.Obj A₂.Obj} {Y Y' : CentredCollage k Q A₂.Obj A₃.Obj}
  {Z Z' : CentredCollage k Q A₁.Obj A₃.Obj}
  {T : CentredPairing X Y Z} {T' : CentredPairing X' Y' Z'}

namespace CentredPairing.Hom

/-- The first face of the morphism of planes is that of the first morphism. -/
theorem toPlaneHom_first (F : Hom T T') :
    HEq (F.toPlaneHom.restrict (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id)
      F.fst.toPlaneHom := by
  refine PlaneHom.heq_of_heq T.toPlane_first T'.toPlane_first
    (fun p q g ↦ Collage.compositeMap_pullback_first (F.cellSquare p q g))
    (fun {p q r} g g' {i j} h c d c' d' hc hd ↦ ?_) fun p {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      (cases hc; cases hd; exact HEq.rfl)
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- The second face of the morphism of planes is that of the second morphism. -/
theorem toPlaneHom_second (F : Hom T T') :
    HEq (F.toPlaneHom.restrict (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id)
      F.snd.toPlaneHom := by
  refine PlaneHom.heq_of_heq T.toPlane_second T'.toPlane_second
    (fun p q g ↦ Collage.compositeMap_pullback_second (F.cellSquare p q g))
    (fun {p q r} g g' {i j} h c d c' d' hc hd ↦ ?_) fun p {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      (cases hc; cases hd; exact HEq.rfl)
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- The composed face of the morphism of planes is that of the morphism of the targets. -/
theorem toPlaneHom_composed (F : Hom T T') :
    HEq (F.toPlaneHom.restrict (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id)
      F.target.toPlaneHom := by
  refine PlaneHom.heq_of_heq T.toPlane_composed T'.toPlane_composed
    (fun p q g ↦ Collage.compositeMap_pullback_composed (F.cellSquare p q g))
    (fun {p q r} g g' {i j} h c d c' d' hc hd ↦ ?_) fun p {i j} h ↦ ?_
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      (cases hc; cases hd; exact HEq.rfl)
  · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

variable {F G : Hom T T'} (η : F ⟶ G)

/-- The first face of the icon of planes is that of the first icon. -/
theorem toPlaneHomFunctor_map_first :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (2 : Fin 3)).toOrderHom OrderHom.id).map
        (toPlaneHomFunctor.map η)) (CentredCollage.Hom.toPlaneHomFunctor.map η.fst) := by
  refine PlaneHom.icon_heq_of_heq T.toPlane_first T'.toPlane_first F.toPlaneHom_first
    G.toPlaneHom_first fun p q g ↦ ?_
  exact CollageHom.icon_heq_of_heq (T.triangle_first p q g) (T'.triangle_first p q g)
    (Collage.compositeMap_pullback_first (F.cellSquare p q g))
    (Collage.compositeMap_pullback_first (G.cellSquare p q g)) fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- The second face of the icon of planes is that of the second icon. -/
theorem toPlaneHomFunctor_map_second :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (0 : Fin 3)).toOrderHom OrderHom.id).map
        (toPlaneHomFunctor.map η)) (CentredCollage.Hom.toPlaneHomFunctor.map η.snd) := by
  refine PlaneHom.icon_heq_of_heq T.toPlane_second T'.toPlane_second F.toPlaneHom_second
    G.toPlaneHom_second fun p q g ↦ ?_
  exact CollageHom.icon_heq_of_heq (T.triangle_second p q g) (T'.triangle_second p q g)
    (Collage.compositeMap_pullback_second (F.cellSquare p q g))
    (Collage.compositeMap_pullback_second (G.cellSquare p q g)) fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- The composed face of the icon of planes is that of the icon of the targets. -/
theorem toPlaneHomFunctor_map_composed :
    HEq ((PlaneHom.restrictFunctor (SimplexCategory.δ (1 : Fin 3)).toOrderHom OrderHom.id).map
        (toPlaneHomFunctor.map η)) (CentredCollage.Hom.toPlaneHomFunctor.map η.target) := by
  refine PlaneHom.icon_heq_of_heq T.toPlane_composed T'.toPlane_composed F.toPlaneHom_composed
    G.toPlaneHom_composed fun p q g ↦ ?_
  exact CollageHom.icon_heq_of_heq (T.triangle_composed p q g) (T'.triangle_composed p q g)
    (Collage.compositeMap_pullback_composed (F.cellSquare p q g))
    (Collage.compositeMap_pullback_composed (G.cellSquare p q g)) fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

variable (T) in
/-- The morphism of planes of an identity is the identity. -/
theorem toPlaneHom_id : (Hom.id T).toPlaneHom = PlaneHom.id T.toPlane := by
  refine PlaneHom.ext_of_comparisons (funext fun p ↦ funext fun q ↦ funext fun g ↦ ?_)
    (fun {p q r} g g' {i j} h c d ↦ ?_) fun p {i j} h ↦ ?_
  · refine CollageHom.ext_of_comparisons ?_ (fun {i j l} h h' c d ↦ ?_) fun i ↦ ?_
    · funext i j h
      fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | rfl
    · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
        fin_cases l <;> (try exact absurd h' (by decide))
      all_goals refine heq_of_eq (Iso.ext ?_)
      exacts [rfl, (Category.comp_id _).trans (X.collage.mulHom_id le_rfl g _ _),
        (Category.comp_id _).trans (Z.collage.mulHom_id le_rfl g _ _),
        (Category.comp_id _).trans (X.collage.mulHom_id g le_rfl _ _), rfl,
        (Category.comp_id _).trans (Z.collage.mulHom_id g le_rfl _ _), rfl,
        (Category.comp_id _).trans (Y.collage.mulHom_id le_rfl g _ _),
        (Category.comp_id _).trans (Y.collage.mulHom_id g le_rfl _ _), rfl]
    · fin_cases i <;> exact HEq.rfl
  all_goals
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

end CentredPairing.Hom

end BraidedDualizability.BrTensModel

end
