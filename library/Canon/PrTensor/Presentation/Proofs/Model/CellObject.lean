import Canon.PrTensor.Presentation.Proofs.Model.CellBasic
import Canon.PrTensor.Presentation.Proofs.Model.CellExistence
import Canon.PrTensor.Presentation.Proofs.Model.HomStrings
import Canon.PrTensor.Presentation.Proofs.Model.StringEnds
import Canon.PrTensor.Presentation.Proofs.Model.UnitData

/-!
# Every vertex of the model is joined to that of a tensor category

A string of length zero over one point on `[0]` is joined by a string of length one to the vertex
of a presentable tensor category, and the string that comes from no point to the vertex of the
category of vector spaces.

## Main results

* `BraidedDualizability.TensModel.moritaStrings.exists_obj`: every vertex is joined to that of a
  tensor category.
* `BraidedDualizability.TensModel.moritaStrings.exists_unit`: the unit vertex is joined to that of
  vector spaces.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

variable {k : Type u} [Field k]

/-- The trivial collage on a point is that of vector spaces. -/
theorem UnitVect.trivialCollage_eq_collage :
    UnitVect.trivialCollage k (Fin ((⦋0⦌ : SimplexCategory).len + 1)) =
      TensorCat.collage (BraidedTensorCat.vect k).toTensorCat :=
  Collage.eq_point _

namespace moritaStrings

/-- Every string of length `0` on `[0]` is joined to that of a tensor category. -/
theorem exists_obj (x : (moritaStrings k).cat 1 0 0) :
    ∃ (S : Canon.TensorCat.{u, u, u + 1} k) (f : (moritaStrings k).cat 1 0 1),
      ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 0)).obj f = TensorCat.moritaObj S := by
  obtain ⟨S, ⟨H⟩⟩ := exists_collageHom_point ((x.1 0).1.collage (fullColour 1))
  obtain ⟨G, -⟩ := moritaCondition.exists_levelHom (x.1 0)
    (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S)) H
  obtain ⟨f, h₁, h₀, -⟩ := LevelCondition.exists_string_ends (C := moritaCondition k) x
    (LevelCondition.constString
      (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S))) G
  exact ⟨S, f, h₁, h₀⟩

/-- The string coming from no point is joined to that of vector spaces. -/
theorem exists_unit (x : (moritaStrings k).cat 0 0 0) :
    ∃ f : (moritaStrings k).cat 1 0 1,
      ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 1)).obj f =
          ((moritaStrings k).restrGamma BrTensModel.Universe.TensorMoritaDiagram.unitMap 0 0).obj
            x ∧
        ((moritaStrings k).restrB 1 0 (SimplexCategory.δ 0)).obj f =
          TensorCat.moritaObj (BraidedTensorCat.vect k).toTensorCat := by
  let S := (BraidedTensorCat.vect k).toTensorCat
  let v := ((moritaStrings k).restrGamma BrTensModel.Universe.TensorMoritaDiagram.unitMap 0 0).obj x
  have hφ : SegalGamma.colour BrTensModel.Universe.TensorMoritaDiagram.unitMap =
      ColourMap.empty 1 0 :=
    ColourMap.ext (funext fun _ ↦ funext fun i : Fin 0 ↦ i.elim0)
  have hL : (v.1 0).1 = LevelData.ofCollage (TensorCat.collage S) := by
    change (x.1 0).1.pullback (SegalGamma.colour BrTensModel.Universe.TensorMoritaDiagram.unitMap)
      OrderHom.id = _
    rw [moritaCondition.eq_empty (x.1 0), hφ]
    exact (LevelData.pullback_empty_empty (P := Fin 1) (Q := Fin 1) OrderHom.id).trans
      (congrArg LevelData.ofCollage UnitVect.trivialCollage_eq_collage)
  have H : CollageHom ((v.1 0).1.collage (fullColour 1)) (TensorCat.collage S) := by
    rw [hL]
    exact CollageHom.id (TensorCat.collage S)
  obtain ⟨G, -⟩ := moritaCondition.exists_levelHom (v.1 0)
    (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S))
    H
  obtain ⟨f, h₁, h₀, -⟩ := LevelCondition.exists_string_ends (C := moritaCondition k)
    (((moritaStrings k).restrGamma BrTensModel.Universe.TensorMoritaDiagram.unitMap 0 0).obj x)
    (LevelCondition.constString
      (moritaCondition.ofCollage (TensorCat.collage S) (TensorCat.isMoritaDiagram_collage S))) G
  exact ⟨f, h₁, h₀⟩

end moritaStrings

end BraidedDualizability.TensModel

end
