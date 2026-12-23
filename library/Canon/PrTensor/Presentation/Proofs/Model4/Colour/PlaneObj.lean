import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.ConstStrings

/-!
# Planes as objects of the diagram of strings of Morita grids

A Morita plane gives the constant string at its grid on one colour. In each variable this map
commutes strictly with restriction, so the cells of labels have their faces on the nose as soon as
the planes do.

## Main definitions

* `BraidedDualizability.BrTensModel.moritaGrids`: the diagram of strings of Morita grids;
* `BraidedDualizability.BrTensModel.planeObj`: the object of a plane.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

variable (k) in
/-- The diagram of strings of Morita grids, from which the model of `BrTens` is built. -/
abbrev moritaGrids : GridDiagram.{u + 1} :=
  (moritaGridCondition k).stringDiagram

variable {p q p' q' : ℕ} (A : Plane k (Fin (p + 1)) (Fin (q + 1)))

/-- The object of a Morita plane: the constant string at its grid on one colour, of any length. -/
def planeObj (hA : A.IsMorita) (l : ℕ := 0) : (moritaGrids k).cat 1 p q l :=
  GridCondition.constString (R := Fin (l + 1)) (moritaGridCondition.ofPlane A hA)

/-- Equal planes have equal objects. -/
theorem planeObj_congr {B : Plane k (Fin (p + 1)) (Fin (q + 1))} (h : A = B) (hA : A.IsMorita)
    (hB : B.IsMorita) (l : ℕ) : planeObj A hA l = planeObj B hB l := by
  subst h
  rfl

variable {A}

/-- The object of a plane restricts in the first direction to that of the restricted plane. -/
theorem restrP_planeObj (hA : A.IsMorita) (l : ℕ) (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) :
    ((moritaGrids k).restrP 1 f q l).obj (planeObj A hA l) =
      planeObj (A.restrict f.toOrderHom OrderHom.id) (hA.restrict _ _) l :=
  (GridCondition.restrP_constString f _).trans (congrArg GridCondition.constString
    (moritaGridCondition.pullback_ofPlane A hA f.toOrderHom OrderHom.id))

/-- The object of a plane restricts in the second direction to that of the restricted plane. -/
theorem restrQ_planeObj (hA : A.IsMorita) (l : ℕ) (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) :
    ((moritaGrids k).restrQ 1 p f l).obj (planeObj A hA l) =
      planeObj (A.restrict OrderHom.id f.toOrderHom) (hA.restrict _ _) l :=
  (GridCondition.restrQ_constString f _).trans (congrArg GridCondition.constString
    (moritaGridCondition.pullback_ofPlane A hA OrderHom.id f.toOrderHom))

/-- The objects of a plane of different lengths restrict to each other. -/
theorem restrS_planeObj (hA : A.IsMorita) {l l' : ℕ} (f : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌) :
    ((moritaGrids k).restrS 1 p q f).obj (planeObj A hA l) = planeObj A hA l' :=
  GridCondition.restrS_constString f _

/-- A restricted plane known to equal a plane gives a face known to equal its object. -/
theorem restrP_planeObj_eq (hA : A.IsMorita) (l : ℕ) (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌)
    {B : Plane k (Fin (p' + 1)) (Fin (q + 1))} (hB : B.IsMorita)
    (h : A.restrict f.toOrderHom OrderHom.id = B) :
    ((moritaGrids k).restrP 1 f q l).obj (planeObj A hA l) = planeObj B hB l :=
  (restrP_planeObj hA l f).trans (planeObj_congr _ h _ hB l)

/-- The same in the second direction. -/
theorem restrQ_planeObj_eq (hA : A.IsMorita) (l : ℕ) (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    {B : Plane k (Fin (p + 1)) (Fin (q' + 1))} (hB : B.IsMorita)
    (h : A.restrict OrderHom.id f.toOrderHom = B) :
    ((moritaGrids k).restrQ 1 p f l).obj (planeObj A hA l) = planeObj B hB l :=
  (restrQ_planeObj hA l f).trans (planeObj_congr _ h _ hB l)

end BraidedDualizability.BrTensModel
