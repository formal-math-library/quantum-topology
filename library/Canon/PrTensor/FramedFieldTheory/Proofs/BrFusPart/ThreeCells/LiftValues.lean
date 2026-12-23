/-
3-cells with adjointable lifts as 3-morphisms of BrFus.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.Compact
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.TopLifts
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.ThreeCellValues

/-!
# Values of 3-cells with adjointable lifts

A 3-cell between good 2-cells with pointed sides whose lifts have adjoints is equivalent to a
3-morphism of `BrFus`.

* `BraidedDualizability.RigidField.exists_three_of_hasAdjointLiftAt`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 4.8 and Theorem 5.21.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart
open TensorCat.TCPresentation (homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- The index of 3-morphisms read among all arrows. -/
abbrev arrowsShape : Fin 4 → SimplexCategory :=
  (consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))

/-- The image of the cell of an arrow is the cell of its point among all arrows. -/
theorem map_cellOfArrowTwo {H Z : NUpleSimplicialSpace.{v} 2} (φ : H ⟶ Z) {p q : H.Obj}
    (f : (H.homSpace p q).Obj) :
    (φ.app (op cellShape)).app (op ⦋0⦌) (cellOfArrowTwo f) =
      (Z.map (simplexIndexIso 0 ⦋1⦌).hom.op).app (op ⦋0⦌) (objMap (arrowsOver φ p q) f) :=
  congrArg (fun t => t.app (op ⦋0⦌) (objMap (homSpaceArrow H p q) f))
    (φ.naturality (simplexIndexIso 0 ⦋1⦌).hom.op)

/-- An arrow between arrows between arrows lifts its point among all arrows. -/
theorem map_arrowsOver_cellOfArrow {X : NUpleSimplicialSpace.{v} 4} {x y : X.Obj}
    {c d : (X.homSpace x y).Obj} {p q : ((X.homSpace x y).homSpace c d).Obj}
    (f : (((X.homSpace x y).homSpace c d).homSpace p q).Obj) (e : threeShape = arrowsShape) :
    (X.map (eqToHom e).op).app (op ⦋0⦌)
        (objMap (arrowsOver (arrowsOver (homSpaceArrow X x y) c d) p q) f) =
      ((arrowsOver (homSpaceArrow X x y) c d).app (op cellShape)).app (op ⦋0⦌)
        (cellOfArrowTwo f) := by
  rw [map_cellOfArrowTwo (Z := (X.curry _⦋1⦌).curry _⦋1⦌)]
  generalize objMap (arrowsOver (arrowsOver (homSpaceArrow X x y) c d) p q) f = w
  refine congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) w) (funext fun i => ?_)
  rw [eqToHom_component]
  fin_cases i <;> rfl

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k}

/-- A functor between 2-morphisms of `BrFus` whose point has adjointable lifts has adjoint
cells. -/
theorem hasAdjointCells_threeCell_of_hasAdjointLiftAt {X Y : (⊤ : SubBrTens k).Obj}
    {C D : (⊤ : SubBrTens k).One X Y} {M N : (⊤ : SubBrTens k).Two C D}
    (f : (⊤ : SubBrTens k).Three M N)
    (hf : HasAdjointLiftAt (A.obj (1 : ℕ)) arrowsShape
      (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))) :
    HasAdjointCells _ (threeCell P f) := by
  have e₀ : threeShape = arrowsShape := funext fun i => by fin_cases i <;> rfl
  have h := hf e₀
  rw [map_arrowsOver_cellOfArrow (P.three f) e₀] at h
  exact (hasAdjointLift_iff P.complete _).1 h

/-- Adjointable functors between 2-morphisms of `BrFus` are its 3-morphisms. -/
theorem three_of_hasAdjointCells_threeCell (hR : R.IsBrFus) {X Y : (⊤ : SubBrTens k).Obj}
    {C D : (⊤ : SubBrTens k).One X Y} {M N : (⊤ : SubBrTens k).Two C D}
    (hX : R.obj X.1) (hY : R.obj Y.1) (hC : R.one C.1) (hD : R.one D.1) (hM : R.two M.1)
    (hN : R.two N.1) (f : (⊤ : SubBrTens k).Three M N)
    (h : HasAdjointCells _ (threeCell P f)) : R.three f.1 := by
  obtain ⟨X, _⟩ := X
  obtain ⟨Y, _⟩ := Y
  obtain ⟨C, _⟩ := C
  obtain ⟨D, _⟩ := D
  obtain ⟨M, _⟩ := M
  obtain ⟨N, _⟩ := N
  exact FFT.three_of_hasAdjointCells P hR (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (C := ⟨C, hC⟩)
    (D := ⟨D, hD⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f h

variable {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} [∀ x y, (C₀.hom x y).EssSurj]
  {x y : (A.obj (1 : ℕ)).Obj} {g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
  {q : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj x} {r : labelObj P C₀ (vectObj P C₀) ⟶ C₀.obj y}
  {σ : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g)} {σ' : r ⟶ q ≫ (C₀.hom x y).obj (hoCat.mk g')}

/-- **3-cells with adjointable lifts between good 2-cells.** Over `BrFus` such a cell is, among
all 3-cells, in the component of a 3-morphism of it. -/
theorem exists_three_of_hasAdjointLiftAt (hR : R.IsBrFus) (hC : Closed P C₀ R)
    (hq : IsPoint P C₀ R q)
    (z : ((((A.obj (1 : ℕ)).homSpace x y).homSpace g g').obj
      (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (h : ∀ j : Fin 2, IsGood P C₀ R σ σ' (q ◁ (C₀.hom x y).map
      (FFT.faceClass ((A.obj (1 : ℕ)).homSpace x y) (FFT.endHom 1 j).op z)))
    (hz : HasAdjointLiftAt (A.obj (1 : ℕ)) arrowsShape
      (((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g').app
        (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z)) :
    ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
      (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
      SSet.π₀.mk (((arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) x y) g g').app
          (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) =
        SSet.π₀.mk (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
          (P.three f)) := by
  obtain ⟨X, Y, C, C', M, N, f, hX, hY, hC₁, hC₂, hM, hN, e⟩ := hC.exists_value_three hq z h
  refine ⟨X, Y, C, C', M, N, f, ?_, e.symm⟩
  exact three_of_hasAdjointCells_threeCell hR hX hY hC₁ hC₂ hM hN f
    (hasAdjointCells_threeCell_of_hasAdjointLiftAt f (hasAdjointLiftAt_congr e.symm hz))

end BraidedDualizability.RigidField

end
