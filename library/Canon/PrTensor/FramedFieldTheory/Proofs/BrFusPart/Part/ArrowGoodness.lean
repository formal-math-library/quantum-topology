/-
Good cells of a pointed space read on arrows between arrows between pointed objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.ThreeValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ArrowImages
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.EdgeGoodness

/-!
# Arrows between pointed objects

The point of a pointed object is a 1-morphism into the object under it. An arrow between arrows
between two pointed objects is good for some pointings exactly when its cell is good.

* `BraidedDualizability.RigidField.pointArrow`: the point of a pointed object.
* `BraidedDualizability.RigidField.exists_isGood_of_isGoodCell`, `isGoodCell_of_isGood`: the
  readings.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras

namespace BraidedDualizability.Reading

/-- Arrows between 1-morphisms with one pinned edge differ by isomorphisms of their ends. -/
theorem exists_iso_of_arrow_eq {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)}
    {hY : IsCompleteNFoldSegal Y} {x y : Y.Obj} {g g' f f' : markedObj hY x ⟶ markedObj hY y}
    (ν : g ⟶ g') (μ : f ⟶ f') (h : HoPoint.arrow ν = HoPoint.arrow μ) :
    ∃ (j : g ≅ f) (j' : f' ≅ g'), ν = j.hom ≫ μ ≫ j'.hom := by
  let hpin := (isMarked_levelCells hY.1.1).isPinned.segal 1
  obtain ⟨i, i', h'⟩ := RigidField.exists_iso_conj_of_arrow_eq
    (ν : (⟨g.edge⟩ : HoPoint hpin) ⟶ ⟨g'.edge⟩) (μ : (⟨f.edge⟩ : HoPoint hpin) ⟶ ⟨f'.edge⟩) h
  exact ⟨⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩,
    ⟨i'.hom, i'.inv, i'.hom_inv_id, i'.inv_hom_id⟩, h'⟩

end BraidedDualizability.Reading

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- The object under the object of a point is the end of the point. -/
theorem markedObj_newUnderObj (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    markedObj P.complete (newUnderObj (n := 2) (pointSpaceTarget P hP R) (1 : ℕ) q) =
      ⟨pointEnd (objectPointAt q)⟩ :=
  congrArg MarkedBicat.mk
    ((levelObject_objMap_objectPoint (pointSpaceTarget P hP R) (1 : ℕ) q).trans
      (objectMark_pointSpaceTarget q))

/-- The point of the object of a point, into the object under it. -/
abbrev pointArrow (q : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
      markedObj P.complete (newUnderObj (n := 2) (pointSpaceTarget P hP R) (1 : ℕ) q) :=
  pointedArr q (markedObj_newUnderObj q)

variable {q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌}

/-- The arrows between the objects of two points. -/
abbrev PointedArrow (q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) : Type (u + 1) :=
  NewArrows (n := 2) (pointSpaceTarget P hP R) (1 : ℕ) q₀ q₁

/-- **A good cell gives a good class.** -/
theorem exists_isGood_of_isGoodCell {c c' : PointedArrow q₀ q₁} (s : NewTwo c c')
    (h : IsGoodCell P hP R (newUnderTwo s)) :
    ∃ (π : pointArrow q₁ ⟶ pointArrow q₀ ≫ newImageOne P.complete c)
      (σ : pointArrow q₁ ⟶ pointArrow q₀ ≫ newImageOne P.complete c'),
      IsGood P (markedComparison P.complete) R π σ
        (pointArrow q₀ ◁ newImageTwo P.complete s) := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  obtain ⟨z, g, g', ν, i, i', h₀, h₁, hπ, hν, he⟩ := exists_repointed_iso_image_two P.complete s
  obtain ⟨f, f', μ, π, σ, hμ, hG⟩ := exists_arrows_of_isGoodCell (IsGoodCell.congr hπ.symm h)
    (markedObj_newUnderObj q₀) (markedObj_newUnderObj q₁) h₀ h₁
  obtain ⟨j, j', hj⟩ := exists_iso_of_arrow_eq ν μ (hν.trans hμ.symm)
  obtain ⟨π', σ', h'⟩ := exists_isGood_whiskerLeft_conj hG (i ≪≫ j) (j' ≪≫ i')
  refine ⟨π', σ', ?_⟩
  convert h' using 2
  simp [he, hj]

/-- **A good class has a good cell.** -/
theorem isGoodCell_of_isGood {c c' : PointedArrow q₀ q₁} (s : NewTwo c c')
    {π : pointArrow q₁ ⟶ pointArrow q₀ ≫ newImageOne P.complete c}
    {σ : pointArrow q₁ ⟶ pointArrow q₀ ≫ newImageOne P.complete c'}
    (h : IsGood P (markedComparison P.complete) R π σ
      (pointArrow q₀ ◁ newImageTwo P.complete s)) :
    IsGoodCell P hP R (newUnderTwo s) := by
  have := kanComplex_pointSpace P hP R P.monoidal.1 (1 : ℕ)
  obtain ⟨z, g, g', ν, i, i', h₀, h₁, hπ, hν, he⟩ := exists_repointed_iso_image_two P.complete s
  obtain ⟨π', σ', h'⟩ := exists_isGood_whiskerLeft_conj h i.symm i'.symm
  have e : i.symm.hom ≫ newImageTwo P.complete s ≫ i'.symm.hom = ν := by simp [he]
  rw [e] at h'
  exact IsGoodCell.congr hπ (isGoodCell_of_pointings (markedObj_newUnderObj q₀)
    (markedObj_newUnderObj q₁) h₀ h₁ ν hν π' σ' h')

end BraidedDualizability.RigidField

end
