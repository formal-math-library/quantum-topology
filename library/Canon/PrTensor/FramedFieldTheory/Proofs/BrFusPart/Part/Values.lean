/-
Values and objects of the part of the pointed space.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Identities
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Objects

/-!
# Values and objects of the part

A symmetric monoidal object over the pointed space whose cells are those of the part on valid
1-cells, good 2-cells and 3-cells with adjointable lifts lies, below dimension three, over labels
of the sub-4-category, and has an object over every object of it.

* `BraidedDualizability.RigidField.isBrTensPartMap_pointedPart`: its values.
* `BraidedDualizability.RigidField.exists_part_object`: its objects.
* `BraidedDualizability.RigidField.mem_range_part_of_restrictions`: no condition on 4-cells.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} {ι : D ⟶ pointed P hP R}
  (hι : ∀ m K z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
    z ∈ cellPart partShapes (partSet P hP R (topSet A)) m K)

include hι in
/-- A cell of the shape of 1-cells of the part is valid. -/
theorem isValidCell_of_mem_part (w : ((D.obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌) :
    IsValidCell P hP R (((ι.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌) w) := by
  have h := (mem_partSet_arrShape P hP R (topSet A)).1
    (mem_of_mem_cellPart (mem_partShapes.2 (Or.inl arrShape_eq)) ((hι _ _ _).1 ⟨w, rfl⟩)) (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

include hι in
/-- A cell of the shape of 2-cells of the part is good. -/
theorem isGoodCell_of_mem_part (w : ((D.obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌) :
    IsGoodCell P hP R (((ι.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌) w) := by
  have h := (mem_partSet_squareShape P hP R (topSet A)).1
    (mem_of_mem_cellPart (mem_partShapes.2 (Or.inr (Or.inl squareShape_eq)))
      ((hι _ _ _).1 ⟨w, rfl⟩)) (𝟙 _)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

include hι in
/-- **The values of the part.** -/
theorem isBrTensPartMap_pointedPart (hC : Closed P (markedComparison P.complete) R)
    (h₃ : ∀ b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        (D.obj (1 : ℕ))).Obj,
      ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
        (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
        IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            ((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) (objMap
          (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))) :
    FFT.IsBrTensPartMap P R (ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) :=
  isBrTensPartMap_of_cells hC ι (isValidCell_of_mem_part hι) (isGoodCell_of_mem_part hι) h₃

include hι in
/-- **The objects of the part.** Over every object of the sub-4-category lies one of the part. -/
theorem exists_part_object (hA : IsSymmetricMonoidalComplete A)
    (hone : ∀ i : (oneLabels P).Bicat (markedComparison P.complete), R.obj i.val.1 →
      IsOneIn P (markedComparison P.complete) R (pointLabel P (markedComparison P.complete) i))
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z)
    {X : BrTensCat k} (hX : R.obj X) :
    ∃ x : (D.obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ))
      (objMap ((ι ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)) x)
      (P.obj ⟨X, trivial⟩) := by
  obtain ⟨y, hy⟩ := exists_pointed_object hP R hA hprod hX
  obtain ⟨x, rfl⟩ := (hι _ _ _).2 (mem_cellPart_zeroIndex hA hone y)
  exact ⟨x, hy⟩

include hι in
/-- A cell is in the part as soon as its restrictions with last index `0` are. -/
theorem mem_range_part_of_restrictions (m : SegalGamma) (K : (Fin 4 → SimplexCategory)ᵒᵖ)
    (z : (((pointed P hP R).obj m).obj K) _⦋0⦌)
    (h : ∀ (K' : Fin 4 → SimplexCategory) (v : K' ⟶ K.unop), K' 3 = ⦋0⦌ →
      (((pointed P hP R).obj m).map v.op).app (op ⦋0⦌) z ∈
        Set.range (((ι.app m).app (op K')).app (op ⦋0⦌))) :
    z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) := by
  refine (hι m K z).2 fun σ hσ v => mem_of_mem_cellPart hσ ((hι m (op σ) _).1 (h σ v ?_))
  rcases mem_partShapes.1 hσ with rfl | rfl | rfl <;> rfl

end BraidedDualizability.RigidField

end
