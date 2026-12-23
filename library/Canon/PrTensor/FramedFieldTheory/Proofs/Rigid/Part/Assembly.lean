/-
The part of a presented space over cp-rigid braided tensor categories.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPairings
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Map
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.MarkedSpace
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Closed

/-!
# The part over `RigidBrTens`

On classes of valid marked 1-cells and good marked 2-cells the marked space of pointed cells has
a symmetric monoidal part. When its objects and its cells below dimension three have adjoints it
has duals below the top dimension, and its cells lie over labels of `RigidBrTens`.

* `BraidedDualizability.FFT.exists_rigidPart_of_classes`: the part.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  PrTensor
open CobordismLow.DualLink
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.FFT

open Reading LevelOne FramedPart RigidField FFTEngine

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) {S : SubBrTens k}

/-- **The rigid part from its classes of cells.** -/
theorem exists_rigidPart_of_classes (hS : S.IsRigidBrTens) (hA : IsSymmetricMonoidal A)
    (L : CellLaws (markedSpace P hP S hA) (validMarked P hP S hA) (goodMarked P hP S hA))
    (hpart : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4)
      (ι : D ⟶ markedSpace P hP S hA) (hD : IsSymmetricMonoidal D),
      (∀ m K, IsComponentInclusion ((ι.app m).app K)) →
      (∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        z ∈ cellPart cellShapes
          (cellClasses (markedSpace P hP S hA) (validMarked P hP S hA) (goodMarked P hP S hA))
          m K) →
      (letI := (segalDiagram_hoPointsDiagram hD).monoidalCategory
        ∀ x : gammaLevel (hoPointsDiagram hD) 1, ∃ y, Nonempty (ExactPairing x y)) ∧
        (∀ j, 0 < j → j ≤ 2 → AdmitsAdjointCells ((D.obj (1 : ℕ)).cells j)) ∧
        (∀ b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
            (D.obj (1 : ℕ))).Obj,
          ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
            (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), S.three f.1 ∧
            IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
              (((ι ≫ markedSpaceι P hP S hA) ≫
                repointedι (n := 2 + 1) A (pointSpaceTarget P hP S)).app (1 : ℕ))) b) (objMap
              (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
              (P.three f))) ∧
        ∀ X : BrTensCat k, S.obj X → ∃ x : (D.obj (1 : ℕ)).Obj,
          IsEquivalentObj (A.obj (1 : ℕ)) (objMap (((ι ≫ markedSpaceι P hP S hA) ≫
            repointedι (n := 2 + 1) A (pointSpaceTarget P hP S)).app (1 : ℕ)) x)
              (P.obj ⟨X, trivial⟩))
    (X : BrTensCat k) (hX : IsCpRigid k X.carrier) :
    ∃ (D : Diagram.{u + 1} 4) (F : D ⟶ A) (x : (D.obj (1 : ℕ)).Obj),
      IsSymmetricMonoidal (trunc D) ∧ HasDuals (trunc D) ∧ IsBrTensPartMap P S F ∧
        IsEquivalentObj (A.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) x) (P.obj ⟨X, trivial⟩) := by
  have hC : Closed P (markedComparison P.complete) S :=
    closed_of_isRigidBrTens (fun x y => essSurj_markedHom P.complete x y) hS
  obtain ⟨D, ι, hι, -, hD⟩ :=
    exists_cellClassesPart L (isSymmetricMonoidal_markedSpace hA (isPointAt_of_segal hP))
  obtain ⟨h₀, h, h₃, hobj⟩ := hpart D ι hD (fun m K => (hι m K).1) (fun m K => (hι m K).2)
  obtain ⟨hD', hd⟩ := hasDuals_truncation_of_exactPairings hD h₀ h
  obtain ⟨x, hx⟩ := hobj X ((hS.1 X).2 hX)
  refine ⟨D, (ι ≫ markedSpaceι P hP S hA) ≫
      repointedι (n := 2 + 1) A (pointSpaceTarget P hP S), x, hD', hd,
    isBrTensPartMap_of_cellClasses hC (markedSpaceι P hP S hA) ι ?_
      (fun w => isValidCell_of_mem) (fun w => isGoodCell_of_mem) h₃, hx⟩
  intro K z hz
  exact ((hι (1 : ℕ) K).2 z).1 hz

end BraidedDualizability.FFT

end
