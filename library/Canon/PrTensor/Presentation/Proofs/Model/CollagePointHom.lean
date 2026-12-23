import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model.CollagePoint

/-!
# Morphisms between collages on one point

A cocontinuous monoidal equivalence of codes gives a morphism of the collages on one point, and a
collage on one point is that of its only category.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory Simplicial
open Functor.LaxMonoidal Functor.Monoidal

namespace BraidedDualizability.TensModel.Collage

universe u

variable {k : Type u} [Field k]

/-- A collage on `[0]` is the collage of its diagonal category. -/
theorem eq_point (B : CollageData k ⦋0⦌) :
    letI := B.monoidal 0
    letI := B.monoidalPreadditive 0
    letI := B.monoidalLinear 0
    haveI : ∀ X : B.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
      fun X ↦ (B.cocontinuous_left le_rfl le_rfl X).preservesColimits
    haveI : ∀ X : B.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X) :=
      fun X ↦ (B.cocontinuous_right le_rfl le_rfl X).preservesColimits
    B = point (B.hom 0 0 le_rfl) := by
  refine ext_of_heq (fun i j h ↦ ?_) (fun {i j l} h h' ↦ ?_) (fun i ↦ ?_)
    (fun {i j l p} h h' h'' ↦ ?_) (fun {i j} h ↦ ?_) fun {i j} h ↦ ?_
  · fin_cases i; fin_cases j; rfl
  · fin_cases i; fin_cases j; fin_cases l; exact HEq.rfl
  · fin_cases i; exact HEq.rfl
  · fin_cases i; fin_cases j; fin_cases l; fin_cases p; exact HEq.rfl
  · fin_cases i; fin_cases j; exact HEq.rfl
  · fin_cases i; fin_cases j; exact HEq.rfl

variable {A B : PrCode k} [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The morphism of collages of a monoidal equivalence. -/
def pointMap (F : A.Obj ⥤ B.Obj) [F.Monoidal] [F.IsEquivalence]
    (hF : IsCocontinuousLinear k F) : CollageHom (point A) (point B) where
  app _ _ _ := F
  cocontinuous _ _ _ := hF
  isEquivalence _ := inferInstanceAs F.IsEquivalence
  μ _ _ X Y := μIso F X Y
  ε _ := εIso F
  μ_naturality_left _ _ _ _ f Y := μ_natural_left F f Y
  μ_naturality_right _ _ X _ _ g := μ_natural_right F X g
  μ_assoc _ _ _ X Y Z := Functor.LaxMonoidal.associativity F X Y Z
  μ_lu _ X := (Functor.LaxMonoidal.left_unitality F X).symm
  μ_ru _ X := (Functor.LaxMonoidal.right_unitality F X).symm

end BraidedDualizability.TensModel.Collage

end
