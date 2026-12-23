/-
Adjoints of the 1-cells of the rigid part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LabelledArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreFull
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibrePaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreVertices
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibreMarked
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.RestrictedAdjoints

/-!
# Adjoints of the 1-cells of the rigid part

* `BraidedDualizability.RigidField.admitsAdjointCells_rigid_one`: the 1-cells of the part have
  adjoints.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}

/-- **Adjoints of the 1-cells of the part.** -/
theorem admitsAdjointCells_rigid_one (hC : Closed P (markedComparison P.complete) R)
    (hR : CarrierClosed P (markedComparison P.complete) R) (ι : D ⟶ markedSpace P hP R hA)
    (hD : IsSymmetricMonoidal D) (hinc : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hrange : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes
        (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
    (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  obtain ⟨θ, hθ, -⟩ := exists_repointedAlongMap_arrows (n := 2) (A := A)
    (Q := pointSpace P hP R) (pointingTarget (pointSpaceι P hP R)) (j := ((1 : ℕ) : SegalGamma))
    (o := endMark P hP R) (funext fun q₀ => (objectMark_pointSpaceTarget q₀).symm)
  have hM := isSymmetricMonoidal_markedSpace (P := P) (hP := hP) (R := R) hA (isPointAt_of_segal hP)
  have hι₀ : ∀ K : Fin 4 → SimplexCategory, (K 0).len = 0 →
      Function.Surjective (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) :=
    fun K hK z => (hrange _ _ z).2 (mem_cellPart_of_len_zero hU L hM hK z)
  have hW' : IsMarked (pinFibreOverMark hA θ ι) := isMarked_pinFibreOver hD (hinc _) hι₀
  obtain ⟨hincl, hran⟩ := isComponentInclusion_and_mem_range_pinFibreIncl (hA := hA) (θ := θ)
    (ι := ι) hM hinc hU L hrange
  exact admitsAdjointCells_of_witnessPart (H := isWitnessMarking_fibre hA θ (fun a => (hθ a 0).1)
      (fun a => (hθ a 0).2.1)) (hW := isMarked_pinFibre hA θ)
    (hW' := hW') (hi := markOf_pinFibreIncl) (hΦ := markOf_fibrePinned hA θ)
    (hΦ' := markOf_pinFibreIncl_fibrePinned) hC hR
    (fun f₀ f₁ φ R' h₀ h₁ hφ => pointing_eq_of_path_fibre hA θ _ (hθ 1 0).2.2.1 (hθ 1 0).2.2.2.1
      (hθ 1 0).2.2.2.2.1 f₀ f₁ φ R' h₀ h₁ hφ)
    (fun μ c hμ => mem_cellsPreimage_goodMarked_iff (fun a b => (hθ a b).1)
      (fun a b => (hθ a b).2.1) μ c hμ)
    hincl hran
    (fun g τ hτ => exists_alikePointings_pinFibreOver θ (fun a => (hθ a 0).1)
      (fun a => (hθ a 0).2.1) hM hinc hU L hrange g hτ)
    (fun f g β => exists_map₂_witnessMap_fibre_eq hA θ β)
    (fun a b => faithful_witnessMap_pinFibreIncl (hinc _) a b)
    (hoPullbackRows.snd θ (Bridge.cellsMap 1 (ι.app (1 : ℕ)) ≫ markedCellsMap P hP R hA))
    (fun c => exists_pinFibreOver_arr (fun a => (hθ a 0).1) (fun a => (hθ a 0).2.1) c)

end BraidedDualizability.RigidField

end
