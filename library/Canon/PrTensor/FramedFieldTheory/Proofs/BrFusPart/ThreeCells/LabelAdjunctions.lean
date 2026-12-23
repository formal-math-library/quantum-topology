/-
Adjunctions among labelled 3-morphisms from adjoint cells.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairAdjointCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PinnedIdentity
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsThree
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels

/-!
# Adjunctions of labels from adjoint cells

A labelled 3-morphism with adjoints up to paths has both adjoints in the bicategory of labels,
as every 1-morphism of the homotopy bicategory between two labels is one of a label.

* `BraidedDualizability.FFT.exists_adjunctions_threeLabel`.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory PrTensor HigherCat HigherCat.NUpleSimplicialSpace
open BraidedDualizability.Reading HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

/-- An arrow whose 1-cell has adjoints has both adjoints in the homotopy bicategory. -/
theorem exists_adjunctions_markedHom {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (g : (V.homSpace x y).Obj)
    (h : HasAdjointCells (V.cells 1) (cellOfArrow g)) :
    (∃ G, Nonempty ((markedHom hV x y).obj (hoCat.mk g) ⊣ G)) ∧
      ∃ F, Nonempty (F ⊣ (markedHom hV x y).obj (hoCat.mk g)) :=
  exists_adjunctions_of_hasAdjointCells
    (hrows := fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
    (hcols := fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (isCompleteSegalSpace_oneCells_two hV) (F := (markedHom hV x y).obj (hoCat.mk g))
    (congrArg SSet.π₀.mk (mapPoint_pinnedι_markedHom hV g)) h

/-- The same, at a named length of indices. -/
theorem exists_adjunctions_markedHomTwo {V : NUpleSimplicialSpace.{v} 2}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} (g : (V.homSpace x y).Obj)
    (h : HasAdjointCells (V.cells 1) (cellOfArrowTwo g)) :
    (∃ G, Nonempty ((markedHom (n := 0) hV x y).obj (hoCat.mk g) ⊣ G)) ∧
      ∃ F, Nonempty (F ⊣ (markedHom (n := 0) hV x y).obj (hoCat.mk g)) :=
  exists_adjunctions_markedHom hV g h

/-- Arrows that meet every class give all the 1-morphisms between their ends. -/
theorem exists_iso_markedHom {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} {ι : Type*} (φ : ι → (V.homSpace x y).Obj)
    (hφ : ∀ z, ∃ i, IsEquivalentObj (V.homSpace x y) (φ i) z)
    (G : markedObj hV x ⟶ markedObj hV y) :
    ∃ i, Nonempty ((markedHom hV x y).obj (hoCat.mk (φ i)) ≅ G) := by
  have := essSurj_markedHom hV x y
  obtain ⟨z, hz⟩ := hoCat.mk_bijective.2 ((markedHom hV x y).objPreimage G)
  obtain ⟨i, hi⟩ := hφ z
  exact ⟨i, ⟨(markedHom hV x y).mapIso
    ((hoCat.nonempty_iso_of_isEquivalentObj hi).some ≪≫ eqToIso hz) ≪≫
      (markedHom hV x y).objObjPreimageIso G⟩⟩

/-- The same, at a named length of indices. -/
theorem exists_iso_markedHomTwo {V : NUpleSimplicialSpace.{v} 2}
    (hV : IsCompleteNFoldSegal V) {x y : V.Obj} {ι : Type*} (φ : ι → (V.homSpace x y).Obj)
    (hφ : ∀ z, ∃ i, IsEquivalentObj (V.homSpace x y) (φ i) z)
    (G : (markedComparisonTwo hV).obj x ⟶ (markedComparisonTwo hV).obj y) :
    ∃ i, Nonempty (((markedComparisonTwo hV).hom x y).obj (hoCat.mk (φ i)) ≅ G) :=
  exists_iso_markedHom hV φ hφ G

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}

/-- The 1-morphism of the homotopy bicategory given by a label. -/
abbrev labelImage {M N : S.Two C D} (g : S.Three M N) :
    (threeComparison P C D).obj (P.two M) ⟶ (threeComparison P C D).obj (P.two N) :=
  ((threeComparison P C D).hom (P.two M) (P.two N)).obj
    (hoCat.mk ((threeLabels P C D).arr g))

/-- Every 1-morphism between the objects of two labels is one of a label. -/
theorem exists_iso_labelImage {M N : S.Two C D}
    (G : (threeComparison P C D).obj (P.two M) ⟶ (threeComparison P C D).obj (P.two N)) :
    ∃ g : S.Three M N, Nonempty (labelImage P g ≅ G) :=
  exists_iso_markedHomTwo (V := threeSpace P C D) (isComplete_twoHom P C D) (x := P.two M)
    (y := P.two N) (fun g : S.Three M N => by with_reducible exact P.three g)
    (by with_reducible exact P.three_essSurj) G

/-- A labelled 3-morphism with adjoint cells has both adjoints among the labels. -/
theorem exists_adjunctions_threeLabel (f : S.Three M N)
    (h : HasAdjointCells _ (threeCell P f)) :
    (∃ g : (⟨N⟩ : (threeLabels P C D).Bicat (threeComparison P C D)) ⟶ ⟨M⟩,
        Nonempty (Bicategory.Adjunction
          (f : (⟨M⟩ : (threeLabels P C D).Bicat (threeComparison P C D)) ⟶ ⟨N⟩) g)) ∧
      ∃ g : (⟨N⟩ : (threeLabels P C D).Bicat (threeComparison P C D)) ⟶ ⟨M⟩,
        Nonempty (Bicategory.Adjunction g
          (f : (⟨M⟩ : (threeLabels P C D).Bicat (threeComparison P C D)) ⟶ ⟨N⟩)) := by
  have hh := exists_adjunctions_markedHomTwo (isComplete_twoHom P C D) (x := P.two M) (y := P.two N)
    (P.three f) h
  let T := (threeLabels P C D).transportData (threeComparison P C D)
  refine ⟨hh.1.elim fun G hG => hG.elim fun R => ?_, hh.2.elim fun G hG => hG.elim fun L => ?_⟩
  · obtain ⟨g, ⟨e⟩⟩ := exists_iso_labelImage P (M := N) (N := M) G
    exact ⟨g, ⟨T.liftAdjunction (a := ⟨M⟩) (b := ⟨N⟩) (f := f) (g := g) (R.ofIsoRight e.symm)⟩⟩
  · obtain ⟨g, ⟨e⟩⟩ := exists_iso_labelImage P (M := N) (N := M) G
    exact ⟨g, ⟨T.liftAdjunction (a := ⟨N⟩) (b := ⟨M⟩) (f := g) (g := f) (L.ofIsoLeft e.symm)⟩⟩

end BraidedDualizability.FFT

end
