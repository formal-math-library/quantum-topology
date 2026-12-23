import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.FiniteEquivalence
import Canon.BraidedDualizability.Invertible.Proofs.Morita

/-!
# Labels of a presented BrTens in the homotopy category on points

In a space presented as `BrTens` every braided tensor category labels an object and every central
algebra of the library under `Canon.Other` a morphism; two algebras label one morphism exactly
when they are Morita equivalent.

* `BraidedDualizability.BrTensModel.Duals.obj`, `hom`: the labels.
* `BraidedDualizability.BrTensModel.Duals.hom_eq_iff`: equal labels mean equivalent algebras.
-/

universe v u

open CategoryTheory HigherCat PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- The point of the homotopy category labelled by a braided tensor category. -/
noncomputable abbrev obj (X : BrTensCat k) : gammaLevel (hoPointsDiagram P.monoidal.1) 1 :=
  Objects.objLabel P ⟨X, trivial⟩

attribute [local instance] brBraided

variable {X Y : BrTensCat k}

/-- The morphism of the homotopy category labelled by a central algebra. -/
noncomputable abbrev hom (Z : Canon.CentralAlgebra (br X) (br Y)) : obj P X ⟶ obj P Y :=
  Objects.arrLabel P (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) ⟨algBack Z, trivial⟩

/-- Two central algebras of the library label one morphism exactly when their translations are
equivalent. -/
theorem arrLabel_eq_iff {U V : (⊤ : SubBrTens k).Obj} (C D : (⊤ : SubBrTens k).One U V) :
    Objects.arrLabel P C = Objects.arrLabel P D ↔ (alg C.1).AreEquivalent (alg D.1) :=
  ⟨fun h => (Invertible.isEquivalentOne_iff C D).1 (Objects.isEquivalentOne_of_arrLabel_eq P h),
    fun h => Objects.arrLabel_eq_of_isEquivalentOne P ((Invertible.isEquivalentOne_iff C D).2 h)⟩

/-- Central algebras label one morphism exactly when they are equivalent. -/
theorem hom_eq_iff (Z W : Canon.CentralAlgebra (br X) (br Y)) :
    hom P Z = hom P W ↔ Z.AreEquivalent W :=
  (arrLabel_eq_iff P _ _).trans
    ⟨fun h => CentralStructureIso.areEquivalent_right (algBackIso W)
        (CentralStructureIso.areEquivalent_left (algBackIso Z) h),
      fun h => CentralStructureIso.areEquivalent_right (algBackIso W).symm
        (CentralStructureIso.areEquivalent_left (algBackIso Z).symm h)⟩

/-- A morphism labelled by a cell is labelled by its translation to the library under
`Canon.Other`. -/
theorem hom_alg (C : CentralAlg X Y) :
    hom P (alg C) = Objects.arrLabel P (X := ⟨X, trivial⟩) (Y := ⟨Y, trivial⟩) ⟨C, trivial⟩ :=
  (arrLabel_eq_iff P _ _).2 (CentralStructureIso.areEquivalent_left (algBackIso (alg C)).symm
    ((arrLabel_eq_iff P (U := ⟨X, trivial⟩) (V := ⟨Y, trivial⟩) ⟨C, trivial⟩ ⟨C, trivial⟩).1 rfl))

/-- Every morphism between labelled points is labelled by a central algebra. -/
theorem hom_surjective (f : obj P X ⟶ obj P Y) :
    ∃ Z : Canon.CentralAlgebra (br X) (br Y), hom P Z = f := by
  obtain ⟨⟨C, _⟩, hC⟩ := Objects.arrLabel_surjective P f
  exact ⟨alg C, (hom_alg P C).trans hC⟩

end BraidedDualizability.BrTensModel.Duals
