import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.TensorCat.TC.Presentation

/-!
# Squares of spaces of arrows

A square of maps `p ≫ π = α ≫ ψ` gives squares on spaces of arrows between named ends and on the
spaces of all arrows.

## Main results

* `BraidedDualizability.BrTensModel.homSpaceMapOfEq_square`, `arrowsMap_square`: the squares.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

namespace BraidedDualizability.BrTensModel

/-- Forgetting the paths of arrows with named ends commutes with maps. -/
theorem homSpaceMapOfEq_homSpaceArrow {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 1)}
    (π : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap π x = x') (hy : objMap π y = y') :
    homSpaceMapOfEq π hx hy ≫ homSpaceArrow Y x' y' =
      homSpaceArrow X x y ≫ (curryMap π).app (op ⦋1⦌) := by
  subst hx hy
  exact NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst π x y k)

/-- The space of arrows at a simplex in the first direction of a complete fold Segal space is
complete. -/
theorem isCompleteNFoldSegal_arrows {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}
    (h : IsCompleteNFoldSegal X) (a : SimplexCategory) :
    IsCompleteNFoldSegal (X.curry.obj (op a)) :=
  ⟨h.1.curry_obj a, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj a⟩

section Squares

variable {n : ℕ} {P' P A' A : NUpleSimplicialSpace.{v} (n + 1)} {p : P' ⟶ P} {π : P ⟶ A}
  {α : P' ⟶ A'} {ψ : A' ⟶ A}

/-- A commuting square gives one on spaces of arrows between named ends. -/
theorem homSpaceMapOfEq_square (e : p ≫ π = α ≫ ψ) {s t : P'.Obj} {x y : P.Obj} {a b : A'.Obj}
    {x' y' : A.Obj} (hs : objMap p s = x) (ht : objMap p t = y) (hx : objMap π x = x')
    (hy : objMap π y = y') (ha : objMap α s = a) (hb : objMap α t = b) (ha' : objMap ψ a = x')
    (hb' : objMap ψ b = y') :
    homSpaceMapOfEq p hs ht ≫ homSpaceMapOfEq π hx hy =
      homSpaceMapOfEq α ha hb ≫ homSpaceMapOfEq ψ ha' hb' := by
  have h₀ : objMap (p ≫ π) s = x' := (congrArg (objMap π) hs).trans hx
  have h₁ : objMap (p ≫ π) t = y' := (congrArg (objMap π) ht).trans hy
  have h₀' : objMap (α ≫ ψ) s = x' := (congrArg (objMap ψ) ha).trans ha'
  have h₁' : objMap (α ≫ ψ) t = y' := (congrArg (objMap ψ) hb).trans hb'
  rw [← homSpaceMapOfEq_comp p π hs ht hx hy h₀ h₁,
    ← homSpaceMapOfEq_comp α ψ ha hb ha' hb' h₀' h₁']
  exact homSpaceMapOfEq_congr e h₀ h₁ h₀' h₁'

/-- A commuting square gives one from the arrows between two objects of its corner to the spaces
of all arrows. -/
theorem arrowsMap_square (e : p ≫ π = α ≫ ψ) {s t : P'.Obj} {a b : A'.Obj} (ha : objMap α s = a)
    (hb : objMap α t = b) :
    (homSpaceArrow P' s t ≫ (curryMap p).app (op ⦋1⦌)) ≫ (curryMap π).app (op ⦋1⦌) =
      homSpaceMapOfEq α ha hb ≫ homSpaceArrow A' a b ≫ (curryMap ψ).app (op ⦋1⦌) := by
  refine Eq.trans ?_ ((congrArg (· ≫ (curryMap ψ).app (op ⦋1⦌))
    (homSpaceMapOfEq_homSpaceArrow α ha hb).symm).trans (Category.assoc _ _ _))
  rw [Category.assoc, Category.assoc, ← NatTrans.comp_app, ← NatTrans.comp_app]
  exact congrArg (fun f => homSpaceArrow P' s t ≫ (curryMap f).app (op ⦋1⦌)) e

end Squares

end BraidedDualizability.BrTensModel

end
