import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.EdgeSystem

/-!
# Morphisms between systems on edges with the same ends

Two systems on edges of the same pair of functors to Drinfeld centres have equal restrictions to
the points, and a bimodule functor respects them, with identities at the points, exactly when it
carries the centered crossing of one to that of the other.

## Main definitions

* `BraidedDualizability.BrTensModel.sourceCompat`, `BraidedDualizability.BrTensModel.targetCompat`:
  the identity comparisons at the points.

## Main results

* `BraidedDualizability.BrTensModel.carriesEdge_edgeSystem_iff`: the crossings to carry.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Simplicial
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P R : PrCode k}
  [MonoidalCategory P.Obj] [MonoidalPreadditive P.Obj]
  [MonoidalLinear k P.Obj] [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : P.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory R.Obj] [MonoidalPreadditive R.Obj]
  [MonoidalLinear k R.Obj] [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : R.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N : PrCode k} [MonoidalLeftAction P.Obj M.Obj] [MonoidalRightAction R.Obj M.Obj]
  [BimoduleCategory k P.Obj R.Obj M.Obj] [IsCocontinuousBimodule P.Obj R.Obj M.Obj]
  [MonoidalLeftAction P.Obj N.Obj] [MonoidalRightAction R.Obj N.Obj]
  [BimoduleCategory k P.Obj R.Obj N.Obj] [IsCocontinuousBimodule P.Obj R.Obj N.Obj]
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {G₀ : A ⥤ Center P.Obj} [G₀.Monoidal] {G₁ : A ⥤ Center R.Obj} [G₁.Monoidal]
  (hG₀ : IsCocontinuousLinear k (G₀ ⋙ Center.forget P.Obj))
  (hG₁ : IsCocontinuousLinear k (G₁ ⋙ Center.forget R.Obj))
  (hbr₀ : ∀ a a' : A, μ G₀ a a' ≫ G₀.map (br a a').hom =
    (β_ (G₀.obj a) (G₀.obj a')).hom ≫ μ G₀ a' a)
  (hbr₁ : ∀ a a' : A, μ G₁ a a' ≫ G₁.map (br a a').hom =
    (β_ (G₁.obj a) (G₁.obj a')).hom ≫ μ G₁ a' a)
  {e : ∀ (a : A) (m : M.Obj), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1}
  {e' : ∀ (a : A) (m : N.Obj), (G₀.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G₁.obj a).1}
  (he : IsCenteredCrossing k M.Obj G₀ G₁ e) (he' : IsCenteredCrossing k N.Obj G₀ G₁ e')

/-- The identity comparison at the source of two systems on edges. -/
abbrev sourceCompat :
    CentralSystem.Compat (CollageHom.id (Collage.point P))
      ((edgeSystem hG₀ hG₁ hbr₀ hbr₁ he).restrict sourcePoint)
      ((edgeSystem hG₀ hG₁ hbr₀ hbr₁ he').restrict sourcePoint) :=
  CentralSystem.Compat.id (centralSystemOfCenter P G₀ hG₀ hbr₀)

/-- The identity comparison at the target of two systems on edges. -/
abbrev targetCompat :
    CentralSystem.Compat (CollageHom.id (Collage.point R))
      ((edgeSystem hG₀ hG₁ hbr₀ hbr₁ he).restrict targetPoint)
      ((edgeSystem hG₀ hG₁ hbr₀ hbr₁ he').restrict targetPoint) :=
  CentralSystem.Compat.id (centralSystemOfCenter R G₁ hG₁ hbr₁)

/-- A bimodule functor respects two systems on edges with identities at the points exactly when it
carries one centered crossing to the other. -/
theorem carriesEdge_edgeSystem_iff (F : BimHom k P.Obj R.Obj M.Obj N.Obj) :
    CarriesEdge F (sourceCompat hG₀ hG₁ hbr₀ hbr₁ he he')
        (targetCompat hG₀ hG₁ hbr₀ hbr₁ he he') ↔
      ∀ a, CarriesCrossing F.obj (fun m ↦ (e a m).hom) fun m ↦ (e' a m).hom := by
  refine forall_congr' fun a ↦ forall_congr' fun (X : M.Obj) ↦ ?_
  change (𝟙 (G₀.obj a).1) ⊵ₗ F.obj.toFunctor.obj X ≫
      Functor.LaxLeftLinear.μₗ F.obj.toFunctor (G₀.obj a).1 X ≫
        F.obj.toFunctor.map (e a X).hom =
    (e' a (F.obj.toFunctor.obj X)).hom ≫ F.obj.toFunctor.obj X ⊴ᵣ (𝟙 (G₁.obj a).1) ≫
      Functor.LaxRightLinear.μᵣ F.obj.toFunctor X (G₁.obj a).1 ↔ _
  simp

end BraidedDualizability.BrTensModel

end
