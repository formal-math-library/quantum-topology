import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Snakes
import Canon.PrTensor.Presentation.Proofs.DualLabels.Duals
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Labels
import Canon.PrTensor.Presentation.Proofs.Duals.Fixing

/-!
# Objects of a presented BrTens have duals

The zigzags of the labelled evaluation and coevaluation of an object and its reverse fix its
points and copoints and commute with the labels of braided functors, so they are invertible.

* `BraidedDualizability.BrTensModel.Duals.exists_isIso_zigzags`, `exists_exactPairing`
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

attribute [local instance] brBraided bopFunctorBraided

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- For every object, the zigzags of a labelled evaluation and coevaluation of it and its reverse
are invertible. -/
theorem exists_isIso_zigzags :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ X : (⊤ : SubBrTens k).Obj, ∃ (W W' : (⊤ : SubBrTens k).Obj)
      (π : BrTensCat.Product X.1 (DualLabels.bopObj DualLabels.hasBopCells_top X).1 W.1)
      (ρ : BrTensCat.Product (DualLabels.bopObj DualLabels.hasBopCells_top X).1 X.1 W'.1),
      IsIso (rightSnake ((DualLabels.Labels.ofPresentation P (fun hD => hD)).unit
          DualLabels.hasBopCells_top ρ)
        ((DualLabels.Labels.ofPresentation P (fun hD => hD)).counit
          DualLabels.hasBopCells_top π)) ∧
      IsIso (leftSnake ((DualLabels.Labels.ofPresentation P (fun hD => hD)).unit
          DualLabels.hasBopCells_top ρ)
        ((DualLabels.Labels.ofPresentation P (fun hD => hD)).counit
          DualLabels.hasBopCells_top π)) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let L := DualLabels.Labels.ofPresentation P (R := (⊤ : SubBrTens k)) (fun hD => hD)
  have hR := DualLabels.hasBopCells_top (k := k)
  choose W π using fun X : BrTensCat k => exists_brProduct X X.bop
  choose W' ρ using fun X : BrTensCat k => exists_brProduct X.bop X
  let g (X : BrTensCat k) :=
    L.unit hR (X := ⟨X, trivial⟩) (W := ⟨W' X, trivial⟩) (Classical.choice (ρ X))
  let e (X : BrTensCat k) :=
    L.counit hR (X := ⟨X, trivial⟩) (W := ⟨W X, trivial⟩) (Classical.choice (π X))
  have hfix (X : BrTensCat k) := L.zigzags_fix hR (X := ⟨X, trivial⟩)
    (W := ⟨W X, trivial⟩) (W' := ⟨W' X, trivial⟩) (Classical.choice (π X)) (Classical.choice (ρ X))
  have hswap {X Y : BrTensCat k} (G : X.carrier ⥤ Y.carrier) [G.Braided]
      (hG : Canon.IsCocontinuousLinear k (brFunctor G))
      (hG' : Canon.IsCocontinuousLinear k (brFunctor (bopFunctor G))) :
      L.restricted hR (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) (brFunctor G) hG ▷ _ ≫ e Y =
          _ ◁ L.restrictedTarget hR (X := ⟨Y.bop, trivial⟩) (Y := ⟨X.bop, trivial⟩)
            (brFunctor (bopFunctor G)) hG' ≫ e X ∧
        g X ≫ _ ◁ L.restricted hR (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) (brFunctor G) hG =
          g Y ≫ L.restrictedTarget hR (X := ⟨Y.bop, trivial⟩) (Y := ⟨X.bop, trivial⟩)
            (brFunctor (bopFunctor G)) hG' ▷ _ := by
    obtain ⟨U, ⟨πU⟩⟩ := exists_brProduct X Y.bop
    obtain ⟨V, ⟨ρV⟩⟩ := exists_brProduct X.bop Y
    exact ⟨L.restricted_whiskerRight_counit_eq hR (U := ⟨U, trivial⟩) hG hG' _ _ πU,
      L.unit_whiskerLeft_restricted_eq hR (V := ⟨V, trivial⟩) hG hG' _ _ ρV⟩
  have hr (X : BrTensCat k) : IsIso (rightSnake (g X) (e X)) :=
    isIso_of_natural_restrictSource P (fun Z => rightSnake (g Z) (e Z))
      (fun Z => (hfix Z).1.1) (fun Z => (hfix Z).1.2)
      (fun {Y Z} G hb hG => TensBridge.rightSnake_natural (@hswap Y Z G hb hG hG).1
        (@hswap Y Z G hb hG hG).2) X
  have hl (X : BrTensCat k) : IsIso (leftSnake (g X.bop) (e X.bop)) :=
    isIso_of_natural_restrictTarget P (fun Z => leftSnake (g Z.bop) (e Z.bop))
      (fun Z => (hfix Z.bop).2.1) (fun Z => (hfix Z.bop).2.2)
      (fun {Y Z} G hb hG =>
        TensBridge.leftSnake_natural
          (@hswap Y.bop Z.bop (bopFunctor G) (@bopFunctorBraided k _ Y Z G hb) hG hG).1
          (@hswap Y.bop Z.bop (bopFunctor G) (@bopFunctorBraided k _ Y Z G hb) hG hG).2) X
  exact fun X =>
    ⟨⟨W X.1, trivial⟩, ⟨W' X.1, trivial⟩, Classical.choice (π X.1), Classical.choice (ρ X.1),
      hr X.1, hl X.1.bop⟩

/-- Every object of a presented BrTens has a dual. -/
theorem exists_exactPairing :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∀ x : gammaLevel (hoPointsDiagram P.monoidal.1) 1, ∃ y, Nonempty (ExactPairing x y) :=
  DualLabels.exists_exactPairing_of_isIso_zigzags P DualLabels.hasBopCells_top
    (exists_isIso_zigzags P)

end BraidedDualizability.BrTensModel.Duals
