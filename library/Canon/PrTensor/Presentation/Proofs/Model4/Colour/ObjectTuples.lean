import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridTuple
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.MoritaGrid
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.SingleColour
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridStringPointIso

/-!
# Families of strings of length zero come from the points

In the diagram of strings of Morita grids with canonical units, with either index of the grids
fixed, every family of strings of length zero on one point comes from one on all the points.

## Main results

* `BraidedDualizability.BrTensModel.moritaGridCondition.exists_tuple_strings`: for strings.
* `moritaGridCondition.exists_tuple_atSecond`: for the diagram with the second index fixed.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridCondition

universe u

variable {k : Type u} [Field k]

namespace moritaGridCondition

/-- Families of strings of length zero over single colours come from strings on all of them. -/
theorem exists_tuple_strings {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
    {φ : Fin m → ColourMap 1 m} (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true)
    (x : Fin m → (moritaGridCondition k).StringCat 1 P Q (Fin 1)) :
    ∃ z : (moritaGridCondition k).StringCat m P Q (Fin 1), ∀ i, Nonempty
      ((restrictStrings (C := moritaGridCondition k) (φ i) OrderHom.id OrderHom.id
        OrderHom.id).obj z ≅ x i) := by
  obtain ⟨L, hL, hU, h⟩ := GridData.exists_pullback_eq hφ (fun i ↦ ((x i).1 0).1)
    (fun i ↦ ((x i).1 0).2.1) (fun i ↦ ((x i).1 0).2.2)
  refine ⟨constString (C := moritaGridCondition k) ⟨L, hL, hU⟩, fun i ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_iso_constString (x i)
  exact ⟨eqToIso ((restrictStrings_constString _ (φ i) OrderHom.id OrderHom.id OrderHom.id).trans
    (congrArg constString (Subtype.ext (h i)))) ≪≫ e⟩

/-- With the second index fixed, families of diagrams on one point come from all the points. -/
theorem exists_tuple_atSecond (q : SimplexCategory) {m a : ℕ}
    (x : Fin m → ((moritaGridCondition k).stringDiagram.atSecond q).cat 1 a 0) :
    ∃ z : ((moritaGridCondition k).stringDiagram.atSecond q).cat m a 0, ∀ i,
      Nonempty ((((moritaGridCondition k).stringDiagram.atSecond q).restrPoint i a 0).obj z ≅
        x i) :=
  exists_tuple_strings (P := Fin (a + 1)) (Q := Fin (q.len + 1)) (isSingleColour_colourMap_proj m) x

end moritaGridCondition

end BraidedDualizability.BrTensModel

end
