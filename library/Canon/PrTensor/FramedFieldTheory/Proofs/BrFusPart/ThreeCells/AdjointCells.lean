/-
Adjoints of all 3-morphisms of BrFus inside a space presented as BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.RegularObject
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.LabelAdjunctions
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.RegularAdjoints

/-!
# Adjoints of the 3-morphisms of BrFus inside BrTens

In a space presented as `BrTens` every labelled 3-morphism of `BrFus` has adjoints: those out of
and into identity 2-morphisms by braiding and finiteness, the others as their transposes.

* `BraidedDualizability.FFT.hasAdjointCells_threeTop`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor BraidedDualizability.Reading BraidedDualizability.ThreeCells

namespace BraidedDualizability.FFT

variable {k : Type u} [Field k] [CharZero k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation (⊤ : SubBrTens k) A)
  (hS : S.IsBrFus) {X Y : S.Obj}

omit [CharZero k] in
/-- Adjoints of the image of a labelled 3-morphism give adjoints of its cell. -/
theorem hasAdjointCells_threeCell_of_adjunctions {T : SubBrTens k}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation T B) {X Y : T.Obj}
    {C D : T.One X Y} {M N : T.Two C D} (f : T.Three M N)
    (hr : ∃ G, Nonempty (labelImage P f ⊣ G)) (hl : ∃ G, Nonempty (G ⊣ labelImage P f)) :
    HasAdjointCells _ (threeCell P f) :=
  hasAdjointCells_cellOfArrowTwo (isComplete_twoHom P C D) (P.three f) hr hl

include hS

/-- A 3-morphism of `BrFus` out of or into an identity 2-morphism has adjoints. -/
theorem hasAdjointCells_threeTop_regular (C : S.One X Y) (Q : S.Two C C) :
    (∀ g : S.Three (Cells.regular C).val Q, HasAdjointCells _ (threeCell P (threeTop g))) ∧
      ∀ g : S.Three Q (Cells.regular C).val, HasAdjointCells _ (threeCell P (threeTop g)) := by
  let L := threeComparison P (oneTop C) (oneTop C)
  obtain ⟨hout, hin⟩ :=
    exists_adjoints_subRegular L hS (nonempty_braidedCategory_regular P (oneTop C)) ⟨Q⟩
  refine ⟨fun g => ?_, fun g => ?_⟩
  · let f : subRegular L ⟶ (⟨Q⟩ : SubCells L) := g
    obtain ⟨h, h'⟩ := hout f
    exact hasAdjointCells_threeCell_of_adjunctions P (threeTop g)
      ⟨_, ⟨((threeLabels P (oneTop C) (oneTop C)).transportData L).mapAdjunction
        ((subData L).mapAdjunction (Bicategory.Adjunction.ofIsLeftAdjoint f))⟩⟩
      ⟨_, ⟨((threeLabels P (oneTop C) (oneTop C)).transportData L).mapAdjunction
        ((subData L).mapAdjunction (Bicategory.Adjunction.ofIsRightAdjoint f))⟩⟩
  · let f : (⟨Q⟩ : SubCells L) ⟶ subRegular L := g
    obtain ⟨h, h'⟩ := hin f
    exact hasAdjointCells_threeCell_of_adjunctions P (threeTop g)
      ⟨_, ⟨((threeLabels P (oneTop C) (oneTop C)).transportData L).mapAdjunction
        ((subData L).mapAdjunction (Bicategory.Adjunction.ofIsLeftAdjoint f))⟩⟩
      ⟨_, ⟨((threeLabels P (oneTop C) (oneTop C)).transportData L).mapAdjunction
        ((subData L).mapAdjunction (Bicategory.Adjunction.ofIsRightAdjoint f))⟩⟩

/-- **Adjoints of the 3-morphisms of `BrFus`, inside `BrTens`.** -/
theorem hasAdjointCells_threeTop {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    HasAdjointCells _ (threeCell P (threeTop f)) := by
  have hid : ∀ {C D : S.One X Y} (M : S.Two C D),
      HasAdjointCells _ (threeCell P (threeTop (⟨𝟙 M.1, S.three_id M.2⟩ : S.Three M M))) :=
    fun M => hasAdjointCells_threeCell_of_isIso P _ ⟨𝟙 M.1, trivial⟩
      (Bicategory.leftUnitor _) (Bicategory.leftUnitor _)
  obtain ⟨Q, g, U, ε, E, F, cE, cF, h₁, a, h₂, hh₁, hac, hai, hh₂, ⟨i⟩⟩ :=
    exists_transposition hS f
  have ha : HasAdjointCells _ (threeCell P (threeTop (⟨a.hom, hac⟩ : S.Three E F))) :=
    hasAdjointCells_threeCell_of_isIso P _ ⟨a.inv, trivial⟩ a.unit.symm a.counit
  refine hasAdjointCells_threeCell_iso P
    (f := threeTop (⟨h₁.1 ≫ a.hom ≫ h₂.1, S.three_comp h₁.2 (S.three_comp hac h₂.2)⟩ :
      S.Three M N)) i
    (hasAdjointCells_threeCell_comp P (threeTop h₁)
      (threeTop (⟨a.hom ≫ h₂.1, S.three_comp hac h₂.2⟩ : S.Three E N)) ?_
      (hasAdjointCells_threeCell_comp P (threeTop (⟨a.hom, hac⟩ : S.Three E F)) (threeTop h₂)
        ha ?_))
  · exact hasAdjointCells_threeCell_induced P
      ⟨(twoTop (Cells.regular C).val, twoTop M, twoTop M),
        CenteredBimod.Composite.ofLeftAction M.1⟩
      ⟨(twoTop Q, twoTop M, twoTop E), cE⟩ (threeTop g)
      (threeTop (⟨𝟙 M.1, S.three_id M.2⟩ : S.Three M M)) (threeTop h₁) hh₁
      ((hasAdjointCells_threeTop_regular P hS C Q).1 g) (hid M)
  · exact hasAdjointCells_threeCell_induced P ⟨(twoTop N, twoTop U, twoTop F), cF⟩
      ⟨(twoTop N, twoTop (Cells.regular D).val, twoTop N),
        CenteredBimod.Composite.ofRightAction N.1⟩
      (threeTop (⟨𝟙 N.1, S.three_id N.2⟩ : S.Three N N)) (threeTop ε) (threeTop h₂) hh₂
      (hid N) ((hasAdjointCells_threeTop_regular P hS D U).2 ε)

end BraidedDualizability.FFT

end
