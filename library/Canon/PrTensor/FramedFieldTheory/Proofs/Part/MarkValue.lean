/-
Pointings of marked vertices as pointings of the markings of their values.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingClassMap

/-!
# Pointings of marked vertices

A marked vertex of a change of objects has two readings: the pointings of the marking evaluated at
the point, and the marking of the chain of its values. Their pointings have the same arrows.

## Main results

* `BraidedDualizability.FFT.FamilyObj.arrow_mapPointing_evalMap_point`: for a family.
* `BraidedDualizability.FramedPart.markArrow_eq_valueMarking`: for a marked vertex.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT.FamilyObj

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hY : ∀ a, IsSegalSpace (Y.obj a))
  (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {e : levelPoint Y 0} {a : ℕ}
  (hr : ∀ a, IsSegalSpace ((powerSpace (Δ[0] : SSet.{u}) Y).obj a))
  (hr' : ∀ b, IsSegalSpace (powerSpace (Δ[0] : SSet.{u}) Y ⋙ (evaluation _ _).obj b))
  (F : SimplexFamily Y e (Δ[0] : SSet.{u}) a)

/-- Over the point the evaluated pointings are those of the marking of the values. -/
theorem arrow_mapPointing_evalMap_point
    (y : (F.pointed (isMarked_pinned_powerSpace hY hc 0)).chain.Marking) (i j : Fin (a + 1))
    (hij : i ≤ j) :
    HoPoint.arrow (mapPointing (evalMap (P := ⟨Y, e, Δ[0], hr, hr', a, F⟩) hY hc pointVertexZero)
        (y.pointing i j hij)) =
      HoPoint.arrow ((F.valueMarking hY hc y).pointing i j hij) :=
  Eq.symm ((PointedChain.arrow_pointing_transportMarking _ _ i j hij).trans rfl)

end BraidedDualizability.FFT.FamilyObj

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  {m : SegalGamma} {a : ℕ}

/-- At a vertex the pointing of a marked simplex is that of the marking of its values. -/
theorem markArrow_eq_valueMarking
    (s : (markedSimplices (readingMarks (τ := τ) hA)).obj ((m, op ⦋a⦌), op ⦋0⦌))
    (v : (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) _⦋0⦌) (i j : Fin (a + 1)) (hij : i ≤ j) :
    markArrow hA s v i j hij =
      HoPoint.arrow ((valueMarking s.1 hA s.2).pointing i j hij) := by
  have := subsingleton_stdSimplex_zero.{u} (op ⦋0⦌)
  obtain rfl : v = FFT.pointVertexZero := Subsingleton.elim _ _
  obtain ⟨z, w⟩ := s
  show HoPoint.arrow (markPointing hA z w FFT.pointVertexZero i j hij) =
    HoPoint.arrow ((valueMarking z hA w).pointing i j hij)
  unfold markPointing valueMarking
  change (FFT.FamilyObj.toChain.obj ((readingFamilies hA).obj (vertexElement z))).data.Marking at w
  dsimp only [readingFamilies, FFT.FamilyObj.toChain, FFT.FamilyObj.toChainObj] at w ⊢
  have hl := FFT.FamilyObj.arrow_mapPointing_evalMap_point (cellsRow hA m) (cellsColumn hA m)
    (FFT.isSegalSpace_powerSpace_row (cellsRow hA m) 0)
    (FFT.isSegalSpace_powerSpace_column (cellsRow hA m) (cellsColumn hA m) 0)
    (readFamily (elementMap (vertexElement z))) w i j hij
  dsimp only [vertexElement, unop_op, SimplexCategory.len_mk] at hl ⊢
  exact hl

end BraidedDualizability.FramedPart

end
