import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso

/-!
# Constant strings in the diagram of strings of grids

In the diagram of strings of grids, the constant string at a grid satisfying a condition restricts
to the constant string at the restricted grid, in every variable and on the nose.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.restrP_constString`, `restrQ_constString`,
  `restrS_constString`.
-/

noncomputable section

open CategoryTheory Simplicial

open Canon

namespace BraidedDualizability.BrTensModel.GridCondition

open TensModel

universe u

variable {k : Type u} [Field k] {C : GridCondition k} {m : ℕ}

variable {a q b : ℕ}

/-- Constant strings restrict to constant strings in the first direction. -/
theorem restrP_constString {a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (L : C.Obj m (Fin (a + 1)) (Fin (q + 1))) :
    (C.stringDiagram.restrP m f q b).obj (constString (R := Fin (b + 1)) L) =
      constString (L.pullback (ColourMap.id m) f.toOrderHom OrderHom.id) :=
  restrictStrings_constString L _ _ _ _

/-- Constant strings restrict to constant strings in the second direction. -/
theorem restrQ_constString {q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌)
    (L : C.Obj m (Fin (a + 1)) (Fin (q + 1))) :
    (C.stringDiagram.restrQ m a f b).obj (constString (R := Fin (b + 1)) L) =
      constString (L.pullback (ColourMap.id m) OrderHom.id f.toOrderHom) :=
  restrictStrings_constString L _ _ _ _

/-- Constant strings restrict to constant strings along maps of lengths. -/
theorem restrS_constString {b' : ℕ} (f : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (L : C.Obj m (Fin (a + 1)) (Fin (q + 1))) :
    (C.stringDiagram.restrS m a q f).obj (constString (R := Fin (b + 1)) L) =
      constString L :=
  (restrictStrings_constString L (ColourMap.id m) OrderHom.id OrderHom.id f.toOrderHom).trans
    (congrArg constString L.pullback_id)

end BraidedDualizability.BrTensModel.GridCondition
