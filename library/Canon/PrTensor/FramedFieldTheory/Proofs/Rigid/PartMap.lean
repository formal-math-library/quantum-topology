/-
Values of parts by valid and good cells.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Assembly.Parts
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Component
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointVertex
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartValues

/-!
# Values of parts of a pointed space

An object of the pointed space lies over the end of a point, so over an object equivalent to a
label of `R`. A symmetric monoidal object over the pointed space whose cells of the shape of
1-cells are valid and of the shape of 2-cells good has its values below dimension three
equivalent to labels of `R`.

* `BraidedDualizability.RigidField.π₀_mk_repointedCell_zero`: a cell of objects lies in the
  component of the mark of its new object.
* `BraidedDualizability.RigidField.isBrTensPartMap_of_cells`: the values.
* `BraidedDualizability.RigidField.isBrTensPartMap_of_cellPart`: the values of a part cut out by
  cells of a space over the pointed space.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open PrTensor.BrTensPresentation (arrowsOver)

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- Components agree when those of their images along an invertible operator do. -/
theorem π₀_mk_eq_of_map_iso {N : ℕ} {Z : NUpleSimplicialSpace.{v} N}
    {s t : Fin N → SimplexCategory} (i : s ≅ t) {x y : (Z.obj (op t)) _⦋0⦌}
    (h : SSet.π₀.mk ((Z.map i.hom.op).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((Z.map i.hom.op).app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  have e : ∀ w : (Z.obj (op t)) _⦋0⦌,
      (Z.map i.inv.op).app (op ⦋0⦌) ((Z.map i.hom.op).app (op ⦋0⦌) w) = w := fun w => by
    rw [map_app_map_app, i.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have := π₀_mk_app_eq (Z.map i.inv.op) h
  rwa [e, e] at this

section Objects

universe v₀ w₀

variable {J : Type w₀} [Category.{v₀} J] {n : ℕ} {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ B ⋙ objectSpace (n + 1)} {j : J}

/-- A cell of objects lies in the component of the mark of its new object. -/
theorem π₀_mk_repointedCell_zero [SSet.KanComplex ((((B.obj j).cells 1) _⦋0⦌) _⦋0⦌)]
    (z : (((repointed B g).obj j).obj (op (cellIndex n ⦋0⦌ ⦋0⦌))) _⦋0⦌) :
    SSet.π₀.mk (repointedCell z) = SSet.π₀.mk (objectMark g j (repointedObject z 0)) :=
  (congrArg SSet.π₀.mk (pinnedι_app_repointedPin z)).symm.trans
    ((π₀_mk_mapPoint_pinnedι (repointedPin z)).trans
      (congrArg SSet.π₀.mk (markOf_repointedPin z)))

end Objects

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- An object of the pointed space lies over an object equivalent to a label of `R`. -/
theorem exists_value_of_pointed_obj (y : ((pointed P hP R).obj (1 : ℕ)).Obj) :
    ∃ X : (⊤ : SubBrTens k).Obj, R.obj X.1 ∧ IsEquivalentObj (A.obj (1 : ℕ))
      (objMap ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)) y) (P.obj X) := by
  let z := (((pointed P hP R).obj (1 : ℕ)).map (toZero (cellIndex 2 ⦋0⦌ ⦋0⦌)).op).app (op ⦋0⦌) y
  obtain ⟨X, hX, he⟩ := exists_value_of_isPoint (isPoint_vertexPointAt z 0)
  have : SSet.KanComplex ((((A.obj (1 : ℕ)).cells 1) _⦋0⦌) _⦋0⦌) :=
    (P.complete.1.1.isSegalSpace_cells_row (by omega) (op ⦋0⦌)).kanComplex_obj _
  refine ⟨X, hX, FFT.isEquivalentObj_of_π₀_mk_eq P.complete ?_ he⟩
  have h := π₀_mk_repointedCell_zero z
  rw [objectMark_pointSpaceTarget] at h
  refine Eq.trans ?_ (π₀_mk_app_eq ((A.obj (1 : ℕ)).map (markIndexHom 2).op) h)
  refine congrArg SSet.π₀.mk (Eq.symm ?_)
  refine (congrArg (fun a => ((A.obj (1 : ℕ)).map (markIndexHom 2).op).app (op ⦋0⦌) a)
    (congrArg (fun t => t.app (op ⦋0⦌) y)
      (((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).naturality
        (toZero (cellIndex 2 ⦋0⦌ ⦋0⦌)).op))).trans ?_
  refine (map_app_map_app (A.obj (1 : ℕ)) _ _ _).trans ?_
  exact (congrArg (fun t : zeroIndex 4 ⟶ zeroIndex 4 =>
    ((A.obj (1 : ℕ)).map (Quiver.Hom.op t)).app (op ⦋0⦌) _) (hom_zeroIndex_ext _ (𝟙 _))).trans
      (congrArg (fun t : (A.obj (1 : ℕ)).obj (op (zeroIndex 4)) ⟶
          (A.obj (1 : ℕ)).obj (op (zeroIndex 4)) => t.app (op ⦋0⦌)
            (objMap ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)) y))
        ((A.obj (1 : ℕ)).map_id (op (zeroIndex 4))))

/-- **Values of a part of the pointed space.** Below dimension three they are equivalent to
labels of `R` when the cells of the shape of 1-cells are valid and those of the shape of 2-cells
good. -/
theorem isBrTensPartMap_of_cells (hC : Closed P (markedComparison P.complete) R)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (F : D ⟶ pointed P hP R)
    (h₁ : ∀ w, IsValidCell P hP R (((F.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌) w))
    (h₂ : ∀ w, IsGoodCell P hP R (((F.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌) w))
    (h₃ : ∀ b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        (D.obj (1 : ℕ))).Obj,
      ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
        (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
        IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            ((F ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) (objMap
          (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))) :
    FFT.IsBrTensPartMap P R (F ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) := by
  refine ⟨fun b => exists_value_of_pointed_obj (objMap (F.app (1 : ℕ)) b), fun b => ?_,
    fun b => ?_, h₃⟩
  · let i := simplexIndexIso 2 ⦋1⦌
    obtain ⟨X, Y, C, hR, he⟩ := exists_value_of_isValidCell hC
      (h₁ (((D.obj (1 : ℕ)).map i.hom.op).app (op ⦋0⦌) b))
    refine ⟨X, Y, C, hR, (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) _ _).2 ?_⟩
    refine π₀_mk_eq_of_map_iso (Z := A.obj (1 : ℕ)) i (Eq.trans ?_ he)
    exact (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) b)
      (((F ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).naturality
          i.hom.op))).symm
  · let i := (cellPlaceIso (n := 2) ⦋1⦌ ⦋1⦌).symm
    obtain ⟨X, Y, C, C', M, hR, he⟩ := exists_value_of_isGoodCell hC
      (h₂ (((D.obj (1 : ℕ)).map i.hom.op).app (op ⦋0⦌) b))
    refine ⟨X, Y, C, C', M, hR, (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (BrTensModel.isCompleteNFoldSegal_arrows
        (BrTensModel.isCompleteNFoldSegal_arrows P.complete ⦋1⦌) ⦋1⦌) _ _).2 ?_⟩
    refine π₀_mk_eq_of_map_iso (Z := A.obj (1 : ℕ)) i (Eq.trans ?_ he)
    exact (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) b)
      (((F ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).naturality
          i.hom.op))).symm

/-- **Values of a part cut out by cells.** Over a space over the pointed space, a part whose
cells lie in classes of cells over valid 1-cells and over good 2-cells has its values below
dimension three equivalent to labels of `R`. -/
theorem isBrTensPartMap_of_cellPart (hC : Closed P (markedComparison P.complete) R)
    {C D : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4} (ψ : C ⟶ pointed P hP R) (ι : D ⟶ C)
    {S : Set (Fin 4 → SimplexCategory)}
    {Q : ∀ (m : SegalGamma) (σ : Fin 4 → SimplexCategory),
      Set (((C.obj m).obj (op σ)) _⦋0⦌)}
    (hι : ∀ K, Set.range (((ι.app (1 : ℕ)).app K).app (op ⦋0⦌)) ⊆ cellPart S Q (1 : ℕ) K)
    (ha : arrShape ∈ S) (hs : squareShape ∈ S)
    (h₁ : ∀ w ∈ Q (1 : ℕ) arrShape,
      IsValidCell P hP R (((ψ.app (1 : ℕ)).app (op arrShape)).app (op ⦋0⦌) w))
    (h₂ : ∀ w ∈ Q (1 : ℕ) squareShape,
      IsGoodCell P hP R (((ψ.app (1 : ℕ)).app (op squareShape)).app (op ⦋0⦌) w))
    (h₃ : ∀ b : ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
        (D.obj (1 : ℕ))).Obj,
      ∃ (X Y : (⊤ : SubBrTens k).Obj) (C C' : (⊤ : SubBrTens k).One X Y)
        (M N : (⊤ : SubBrTens k).Two C C') (f : (⊤ : SubBrTens k).Three M N), R.three f.1 ∧
        IsEquivalentObj _ (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            (((ι ≫ ψ) ≫
                repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))) b) (objMap
          (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (P.three f))) :
    FFT.IsBrTensPartMap P R ((ι ≫ ψ) ≫ repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)) :=
  isBrTensPartMap_of_cells hC _
    (fun w => h₁ _ (mem_of_mem_cellPart ha (hι _ ⟨w, rfl⟩)))
    (fun w => h₂ _ (mem_of_mem_cellPart hs (hι _ ⟨w, rfl⟩))) h₃

end BraidedDualizability.RigidField

end
