/-
Component inclusions on spaces of arrows.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PinnedRows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells

/-!
# Component inclusions on spaces of arrows

Component inclusions are component inclusions on spaces of arrows.

## Main results

* `BraidedDualizability.FramedPart.isComponentInclusion_homSpaceMap`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DualLink

namespace BraidedDualizability.FramedPart

variable {n : ℕ}

/-- The levels with fixed later indices, as a functor of the first one. -/
abbrev firstSlice (k : Fin n → SimplexCategory) :
    SimplexCategoryᵒᵖ ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  (Prod.sectL SimplexCategory k ⋙ consFunctor n).op

variable {X X' : NUpleSimplicialSpace.{u} (n + 1 + 1)} (φ : X' ⟶ X)

/-- A levelwise component inclusion is one on spaces of arrows. -/
theorem isComponentInclusion_homSpaceMap {X X' : NUpleSimplicialSpace.{u} (n + 1)} {φ : X' ⟶ X}
    (hφ : ∀ K, IsComponentInclusion (φ.app K)) (x y : X'.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion ((homSpaceMap φ x y).app K) :=
  (hφ _).hoPullback_map (.of_isIso (𝟙 _)) ((hφ _).tensorHom (hφ _))
    (congrArg (fun t => NatTrans.app t K) (show
      lift (X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X'.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
          ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
      (curryMap φ).app (op ⦋1⦌) ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) by ext : 1 <;> simp))
    (congrArg (fun t => NatTrans.app t K) (show lift (X'.objPoint x) (X'.objPoint y) ≫
          ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (X.objPoint (objMap φ x)) (X.objPoint (objMap φ y)) by
      ext : 1 <;> simp [objPoint_comp_curryMap]))

end BraidedDualizability.FramedPart
