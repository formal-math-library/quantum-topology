import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Duals
import Canon.PrTensor.Presentation.Proofs.DualLabels.Zigzag

/-!
# Duals of objects from invertible zigzags

When the zigzags of the labelled evaluation and coevaluation of each object and its reverse are
invertible, every object of the monoidal category on points of a presented space has a dual.

* `BraidedDualizability.DualLabels.exists_exactPairing_of_isIso_zigzags`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor

namespace BraidedDualizability.DualLabels

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation S A) (hS : HasBopCells S)
  (h : letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ X : S.Obj, ∃ (W W' : S.Obj) (π : BrTensCat.Product X.1 (bopObj hS X).1 W.1)
      (ρ : BrTensCat.Product (bopObj hS X).1 X.1 W'.1),
      IsIso (rightSnake ((Labels.ofPresentation P (fun hD => hD)).unit hS ρ)
        ((Labels.ofPresentation P (fun hD => hD)).counit hS π)) ∧
      IsIso (leftSnake ((Labels.ofPresentation P (fun hD => hD)).unit hS ρ)
        ((Labels.ofPresentation P (fun hD => hD)).counit hS π)))

include hS h

/-- Every object has a dual when the zigzags of the labelled pairs are invertible. -/
theorem exists_exactPairing_of_isIso_zigzags :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram P.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).symmetricCategory
  intro x
  obtain ⟨X, ⟨i⟩⟩ := Objects.exists_objLabel_iso P x
  obtain ⟨W, W', π, ρ, hr, hl⟩ := h X
  obtain ⟨p⟩ := nonempty_exactPairing_of_isIso_zigzags _ _ hr hl
  let : ExactPairing (Objects.objLabel P (bopObj hS X)) (Objects.objLabel P X) := p
  let q : ExactPairing (Objects.objLabel P X) (Objects.objLabel P (bopObj hS X)) :=
    BraidedCategory.exactPairing_swap (Objects.objLabel P (bopObj hS X)) (Objects.objLabel P X)
  let := q
  exact ⟨Objects.objLabel P (bopObj hS X), ⟨exactPairingCongrLeft i.symm⟩⟩

end BraidedDualizability.DualLabels
