/-
Top cells of a part of the pointed space as cells between pointed arrows.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Duals.GoodCells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Invariance
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Values
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.Laws
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.LiftValues
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.DualsPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEnds
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.EdgeGoodness

/-!
# Top cells of a part read between pointed arrows

A cell of dimension three of a part of the pointed space lies over a cell between two arrows
between two arrows between the objects of its new objects. The two ends of that cell are read by
2-cells of the part, so they are good between arrows with pointed sides.

* `BraidedDualizability.RigidField.exists_goodFaces`: the reading.
* `BraidedDualizability.RigidField.exists_three_pointedPart`: over `BrFus` the cell is a
  3-morphism of it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- A good cell read between named ends of given points. -/
theorem exists_arrows_of_isGoodCell
    {z : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌} (hz : IsGoodCell P hP R z)
    {q₀ q₁ : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌} {x y : levelHomotopyBicat P.complete.1.1}
    (hx : x = ⟨pointEnd (objectPointAt q₀)⟩) (hy : y = ⟨pointEnd (objectPointAt q₁)⟩)
    (h₀ : repointedObject z 0 = q₀) (h₁ : repointedObject z 1 = q₁) :
    ∃ (f f' : x ⟶ y) (μ : f ⟶ f') (π : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f)
      (σ : pointedArr q₁ hy ⟶ pointedArr q₀ hx ≫ f'),
      HoPoint.arrow μ = HoArrow.ofEdge (repointedPin z) ∧
        IsGood P (markedComparison P.complete) R π σ (pointedArr q₀ hx ◁ μ) := by
  subst h₀ h₁ hx hy
  exact hz

/-- The object of a new object is the end of its point. -/
theorem markedObj_markedEnd (p : ((pointSpace P hP R).obj (1 : ℕ)) _⦋0⦌) :
    markedObj P.complete (markedEnd (pointSpaceTarget P hP R) (1 : ℕ) p) =
      ⟨pointEnd (objectPointAt p)⟩ :=
  congrArg MarkedBicat.mk
    ((levelObject_markObj _).trans (objectMark_pointSpaceTarget p))

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}
  (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)

include hι in
/-- **The ends of a top cell of the part are good.** -/
theorem exists_goodFaces
    (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (x y : (A.obj (1 : ℕ)).Obj)
      (q : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
        markedObj P.complete x)
      (r : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
        markedObj P.complete y)
      (g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj)
      (z : ((((A.obj (1 : ℕ)).homSpace x y).homSpace g g').obj
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌),
      IsPoint P (markedComparison P.complete) R q ∧
        (∀ j : Fin 2, ∃ (π : r ⟶ q ≫ (markedHom P.complete x y).obj (hoCat.mk g))
            (σ : r ⟶ q ≫ (markedHom P.complete x y).obj (hoCat.mk g')),
          IsGood P (markedComparison P.complete) R π σ (q ◁ (markedHom P.complete x y).map
            (FFT.faceClass ((A.obj (1 : ℕ)).homSpace x y) (FFT.endHom 1 j).op z))) ∧
        objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            ((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b =
          ((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g').app
            (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z := by
  let g₁ := pointSpaceTarget P hP R
  obtain ⟨Q, g, g', z, hz⟩ := exists_repointed_lift g₁ (1 : ℕ) P.complete.1
    (((ι.app (1 : ℕ)).app (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))).app (op ⦋0⦌) b)
  let x := markedEnd g₁ (1 : ℕ) (Q 0)
  let y := markedEnd g₁ (1 : ℕ) (Q 1)
  refine ⟨x, y, pointedArr (Q 0) (markedObj_markedEnd (Q 0)),
    pointedArr (Q 1) (markedObj_markedEnd (Q 1)), g, g', z, isPoint_pointedArr _ _,
    fun j => exists_isGood_markedHom_of_edge _ fun s hs => ?_, ?_⟩
  · have hf : (((pointed P hP R).obj (1 : ℕ)).map (endIndex j).op).app (op ⦋0⦌)
        (((ι.app (1 : ℕ)).app (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))).app (op ⦋0⦌) b) ∈
        Set.range (((ι.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌)) :=
      ⟨((D.obj (1 : ℕ)).map (endIndex j).op).app (op ⦋0⦌) b,
        congrArg (fun t => t.app (op ⦋0⦌) b) ((ι.app (1 : ℕ)).naturality (endIndex j).op)⟩
    obtain ⟨c, hc⟩ := hf
    rw [← hz] at hc
    have hz' : IsGoodCell P hP R (repointedSquare g₁ (1 : ℕ) Q s) :=
      IsGoodCell.congr ((π₀_repointedSquare_eq g₁ (1 : ℕ) Q z j hs).trans
        (congrArg SSet.π₀.mk hc.symm)).symm (isGoodCell_of_mem_part hι c)
    obtain ⟨f₀, f₁, μ, π, σ, hμ, hG⟩ := exists_arrows_of_isGoodCell hz'
      (markedObj_markedEnd (Q 0)) (markedObj_markedEnd (Q 1))
      (repointedObject_repointedArrow g₁ (1 : ℕ) Q _ 0)
      (repointedObject_repointedArrow g₁ (1 : ℕ) Q _ 1)
    exact ⟨f₀, f₁, μ, π, σ, hμ.trans
      (congrArg HoArrow.ofEdge (repointedPin_repointedArrow g₁ (1 : ℕ) Q s)), hG⟩
  · refine (congrArg (fun t => (((repointedι A g₁).app (1 : ℕ)).app
      (op ((consFunctor 3).obj (⦋1⦌, cubeTail)))).app (op ⦋0⦌) t) hz.symm).trans ?_
    exact repointedι_repointedArrow g₁ (1 : ℕ) Q (op cubeTail) _

include hι in
/-- The image of a top cell of the part has adjointable lifts. -/
theorem hasAdjointLiftAt_of_mem_part
    (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (D.obj (1 : ℕ))).Obj) :
    HasAdjointLiftAt (A.obj (1 : ℕ)) arrowsShape
      (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
        ((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) := by
  intro e'
  have h := ((hι (1 : ℕ) (op arrowsShape) _).1 ⟨b, rfl⟩ (globularShape 4 3)
    (mem_partShapes.2 (Or.inr (Or.inr rfl))) (eqToHom (threeShape_eq.symm.trans e'))).2.2 rfl (𝟙 _)
    threeShape_eq
  rw [imageCellAt_map, imageCellAt_map, map_map_point, map_map_point, eqToHom_trans,
    eqToHom_trans] at h
  simp only [imageCellAt, CategoryTheory.Functor.map_id] at h
  exact h

include hι in
/-- **The 3-cells of the part over `BrFus`.** -/
theorem exists_three_pointedPart (hR : R.IsBrFus) (hA : IsSymmetricMonoidalComplete A)
    (b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (D.obj (1 : ℕ))).Obj) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
      IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
          ((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) (objMap
        (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f)) := by
  have c₃ := BrTensModel.isCompleteNFoldSegal_arrows (BrTensModel.isCompleteNFoldSegal_arrows
    (BrTensModel.isCompleteNFoldSegal_arrows (hA.2 (1 : ℕ)) ⦋1⦌) ⦋1⦌) ⦋1⦌
  obtain ⟨x, y, q, r, g, g', z, hq, hfaces, hz⟩ := exists_goodFaces hι b
  obtain ⟨π, σ, h₀⟩ := hfaces 0
  obtain ⟨π₁, σ₁, h₁⟩ := hfaces 1
  have hC₀ : ∀ x y, ((markedComparison P.complete).hom x y).EssSurj :=
    fun x y => essSurj_markedHom P.complete x y
  have := hC₀
  have hC := FFT.closed_of_isBrFus (P := P) (C₀ := markedComparison P.complete) hR hC₀
  have h : ∀ j : Fin 2, IsGood P (markedComparison P.complete) R π σ
      (q ◁ (markedHom P.complete x y).map
        (FFT.faceClass ((A.obj (1 : ℕ)).homSpace x y) (FFT.endHom 1 j).op z)) := by
    refine Fin.forall_fin_two.2 ⟨h₀, ?_⟩
    have h := hC.isGood_comp (hC.isGood_comp
      (FFT.isGood_of_isIso hR hC₀ h₀.source h₁.source (𝟙 _)) h₁)
      (FFT.isGood_of_isIso hR hC₀ h₁.target h₀.target (𝟙 _))
    rwa [Category.id_comp, Category.comp_id] at h
  have hlift := hasAdjointLiftAt_of_mem_part hι b
  rw [hz] at hlift
  obtain ⟨X, Y, C, C', M, N, f, hf, e'⟩ :=
    exists_three_of_hasAdjointLiftAt (C₀ := markedComparison P.complete) hR hC hq z h hlift
  refine ⟨X, Y, C, C', M, N, f, hf, ?_⟩
  rw [hz]
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal c₃ _ _).2 e'

end BraidedDualizability.RigidField

end
