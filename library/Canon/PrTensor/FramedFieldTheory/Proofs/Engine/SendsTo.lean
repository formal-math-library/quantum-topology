/-
Values of coherent maps read through their strict models.
-/
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.Strictification
import Canon.PrTensor.FramedFieldTheory
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Theories

/-!
# Values of coherent maps read through their strict models

A cell whose value under a coherent map is in the component of a given cell is sent to that cell
by the strict model, up to equivalence in every space of cells with free ends.

## Main results

* `BraidedDualizability.FFTEngine.sendsTo_id`, `BraidedDualizability.FFTEngine.sendsTo_one`,
  `BraidedDualizability.FFTEngine.sendsTo_two`, `BraidedDualizability.FFTEngine.sendsTo_three`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (arrowsFunctor)

namespace BraidedDualizability.FFTEngine

variable {n : ℕ} {F A : Diagram.{v} n}

/-- The strict model sends a cell into the component of the image of any cell in the component
of its value. -/
theorem nonempty_edge_strictify (Z : (symmMonoidalFun F A).Obj)
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {c : ((F.obj d.1).obj d.2) _⦋0⦌}
    {a : ((A.obj d.1).obj d.2) _⦋0⦌} (h : SSet.π₀.mk (valueAt d c Z) = SSet.π₀.mk a) :
    Nonempty (SSet.Edge ((((symmMonoidalFun.strictify Z).app d.1).app d.2).app (op ⦋0⦌) c)
      ((((symmMonoidalFun.resolutionUnit A).app d.1).app d.2).app (op ⦋0⦌) a)) := by
  refine nonempty_edge_of_π₀_mk_eq _ ((symmMonoidalFun.π₀_mk_strictify Z d.1 d.2 c).trans ?_)
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _)))

/-- Objects are sent to objects in the component of their values. -/
theorem sendsTo_id (Z : (symmMonoidalFun F A).Obj) {c : (F.obj (1 : ℕ)).Obj}
    {a : (A.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk (valueAt (F := F) ((((1 : ℕ) : SegalGamma), op (zeroIndex n))) c Z) =
      SSet.π₀.mk a) :
    symmMonoidalFun.SendsTo (𝟭 _) Z c a :=
  isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_strictify (d := ((((1 : ℕ) : SegalGamma), op (zeroIndex n)))) Z (c := c) (a := a) h)

/-- The index of the arrows in the first direction. -/
abbrev oneIndex (n : ℕ) : Fin (n + 1) → SimplexCategory :=
  (consFunctor n).obj (⦋1⦌, zeroIndex n)

/-- The index of the 2-morphisms. -/
abbrev twoIndex (n : ℕ) : Fin (n + 2) → SimplexCategory :=
  (consFunctor (n + 1)).obj (⦋1⦌, oneIndex n)

/-- The index of the 3-morphisms. -/
abbrev threeIndex (n : ℕ) : Fin (n + 3) → SimplexCategory :=
  (consFunctor (n + 2)).obj (⦋1⦌, twoIndex n)

/-- Arrows are sent to arrows in the component of their values. -/
theorem sendsTo_one {F A : Diagram.{v} (n + 1)} (Z : (symmMonoidalFun F A).Obj)
    {c : ((arrowsFunctor n).obj (F.obj (1 : ℕ))).Obj}
    {a : ((arrowsFunctor n).obj (A.obj (1 : ℕ))).Obj}
    (h : SSet.π₀.mk (valueAt (F := F) ((((1 : ℕ) : SegalGamma), op (oneIndex n))) c Z) =
      SSet.π₀.mk a) :
    symmMonoidalFun.SendsTo (arrowsFunctor n) Z c a :=
  isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_strictify (d := ((((1 : ℕ) : SegalGamma), op (oneIndex n)))) Z (c := c) (a := a) h)

/-- 2-morphisms are sent to 2-morphisms in the component of their values. -/
theorem sendsTo_two {F A : Diagram.{v} (n + 2)} (Z : (symmMonoidalFun F A).Obj)
    {c : ((arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj (F.obj (1 : ℕ))).Obj}
    {a : ((arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj (A.obj (1 : ℕ))).Obj}
    (h : SSet.π₀.mk (valueAt (F := F) ((((1 : ℕ) : SegalGamma), op (twoIndex n))) c Z) =
      SSet.π₀.mk a) :
    symmMonoidalFun.SendsTo (arrowsFunctor (n + 1) ⋙ arrowsFunctor n) Z c a :=
  isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_strictify (d := ((((1 : ℕ) : SegalGamma), op (twoIndex n)))) Z (c := c) (a := a) h)

/-- 3-morphisms are sent to 3-morphisms in the component of their values. -/
theorem sendsTo_three {F A : Diagram.{v} (n + 3)} (Z : (symmMonoidalFun F A).Obj)
    {c : ((arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj
      (F.obj (1 : ℕ))).Obj}
    {a : ((arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n).obj
      (A.obj (1 : ℕ))).Obj}
    (h : SSet.π₀.mk (valueAt (F := F) ((((1 : ℕ) : SegalGamma), op (threeIndex n))) c Z) =
      SSet.π₀.mk a) :
    symmMonoidalFun.SendsTo (arrowsFunctor (n + 2) ⋙ arrowsFunctor (n + 1) ⋙ arrowsFunctor n)
      Z c a :=
  isEquivalentObj_of_nonempty_edge _
    (nonempty_edge_strictify (d := ((((1 : ℕ) : SegalGamma), op (threeIndex n)))) Z (c := c) (a := a) h)

end BraidedDualizability.FFTEngine
