/-
Pointings over the arrows between new objects, for the rigid part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LabelledArrows
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibreCells
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.FibrePaths
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.HomFibrePointings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PartRange
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibreMarked
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PinFibrePart

/-!
# Pointings over the arrows between new objects in the rigid part

* `BraidedDualizability.RigidField.exists_homFibrePointings_part`: the cells of the part over the
  arrows between two new objects have pointings with good arrows and lifts.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismProgram.Noncompact
open CobordismGeneral.Algebras

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k} {hA : IsSymmetricMonoidal A}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}

/-- **Pointings over the arrows between new objects in the part.** -/
theorem exists_homFibrePointings_part (ι : D ⟶ markedSpace P hP R hA) (hD : IsSymmetricMonoidal D)
    (hinc : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hrange : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      z ∈ cellPart cellShapes
        (cellClasses (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA)) m K)
    (L : CellLaws (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (hU : CellUnits (markedSpace P hP R hA) (validMarked P hP R hA) (goodMarked P hP R hA))
    (q : Fin 2 → ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    HomFibrePointings ((ι ≫ markedSpaceι P hP R hA).app (1 : ℕ)) q := by
  obtain ⟨θ, hθ, hlabels⟩ := exists_repointedAlongMap_arrows (n := 2) (A := A)
    (Q := pointSpace P hP R) (pointingTarget (pointSpaceι P hP R)) (j := ((1 : ℕ) : SegalGamma))
    (o := endMark P hP R) (funext fun q₀ => (objectMark_pointSpaceTarget q₀).symm)
  obtain ⟨Λ, hΛ, hpins, hlinc, hlab⟩ := hlabels q
  have hM := isSymmetricMonoidal_markedSpace (P := P) (hP := hP) (R := R) hA (isPointAt_of_segal hP)
  have hι₀ : ∀ K : Fin 4 → SimplexCategory, (K 0).len = 0 →
      Function.Surjective (((ι.app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) :=
    fun K hK z => (hrange _ _ z).2 (mem_cellPart_of_len_zero hU L hM hK z)
  obtain ⟨hincl, hran⟩ := isComponentInclusion_and_mem_range_pinFibreIncl (hA := hA) (θ := θ)
    (ι := ι) hM hinc hU L hrange
  exact IsWitnessMarking.exists_pinFibre_pointings (hW := isMarked_pinFibre hA θ)
    (hW' := isMarked_pinFibreOver hD (hinc _) hι₀)
    (isWitnessMarking_fibre hA θ (fun a => (hθ a 0).1) (fun a => (hθ a 0).2.1))
    (fun f₀ f₁ φ R' h₀ h₁ hφ => pointing_eq_of_path_fibre hA θ _ (hθ 1 0).2.2.1 (hθ 1 0).2.2.2.1
      (hθ 1 0).2.2.2.2.1 f₀ f₁ φ R' h₀ h₁ hφ)
    (fun μ c hμ => mem_cellsPreimage_goodMarked_iff (fun a b => (hθ a b).1)
      (fun a b => (hθ a b).2.1) μ c hμ)
    hincl hran hΛ hpins hlinc hlab

end BraidedDualizability.RigidField

end
