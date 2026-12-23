import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CenteredPlaneHom
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CellData

/-!
# The cells of all of `BrTens` in strings of Morita grids

In the diagram of strings of Morita grids with canonical units a braided tensor category is the
object of its plane on a point, a central algebra that on an edge, a centered bimodule category
that on a square, a centered functor the string of length one of its morphism of planes and a
transformation the morphism of strings of its icon.

## Main definitions

* `BraidedDualizability.BrTensModel.objCell`, `oneCell`, `twoCell`, `threeCell`, `fourCell`: the
  cells.
* `BraidedDualizability.BrTensModel.topLabels`: the cells with their faces.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}

/-- The vertex of a braided tensor category. -/
abbrev objCell (A : PrTensor.BrTensCat k) : (moritaGrids k).cat 1 0 0 0 :=
  planeObj (objPlane A (Fin 1)) (isMorita_objPlane A _)

/-- The edge of a central algebra. -/
abbrev oneCell (C : PrTensor.CentralAlg A B) : (moritaGrids k).cat 1 1 0 0 :=
  planeObj (onePlane C) (isMorita_onePlane C)

/-- The square of a centered bimodule category. -/
abbrev twoCell (M : PrTensor.CenteredBimod C D) : (moritaGrids k).cat 1 1 1 0 :=
  planeObj (bimodPlane M) (isMorita_bimodPlane M)

/-- The edge of a central algebra joins the vertices of its two braided categories. -/
theorem oneCell_faces (C : PrTensor.CentralAlg A B) :
    ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 0 0).obj (oneCell C) = objCell A ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 0 0).obj (oneCell C) = objCell B :=
  ⟨restrP_planeObj_eq _ 0 _ _ (onePlane_source C),
    restrP_planeObj_eq _ 0 _ _ (onePlane_target C)⟩

/-- The degenerate square at the vertex of a braided tensor category. -/
theorem restrQ_objCell (A : PrTensor.BrTensCat k) :
    ((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A) =
      planeObj (objPlane A (Fin 2)) (isMorita_objPlane A _) :=
  restrQ_planeObj_eq _ 0 _ _ (objPlane_restrict_of_subsingleton A (Fin 1) (Fin 2) _ _)

/-- The square of a centered bimodule category lies between the edges of its two central algebras
and degenerate sides. -/
theorem twoCell_faces (M : PrTensor.CenteredBimod C D) :
    ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 0).obj (twoCell M) = oneCell C ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 0).obj (twoCell M) = oneCell D ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 0).obj (twoCell M) =
        ((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 0).obj (twoCell M) =
        ((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B) :=
  ⟨restrQ_planeObj_eq _ 0 _ _ (bimodPlane_source M),
    restrQ_planeObj_eq _ 0 _ _ (bimodPlane_target M),
    (restrP_planeObj_eq _ 0 _ _ (bimodPlane_left M)).trans (restrQ_objCell A).symm,
    (restrP_planeObj_eq _ 0 _ _ (bimodPlane_right M)).trans (restrQ_objCell B).symm⟩

section Functors

variable {M N : PrTensor.CenteredBimod C D}

/-- The string of a centered functor. -/
abbrev threeCell (f : M ⟶ N) : (moritaGrids k).cat 1 1 1 1 :=
  planeHomObj ((centeredPlaneHomFunctor M N).obj f) (isMorita_bimodPlane M) (isMorita_bimodPlane N)

/-- The morphism of strings of a transformation. -/
abbrev fourCell {f g : M ⟶ N} (η : f ⟶ g) : threeCell f ⟶ threeCell g :=
  planeIconHom (isMorita_bimodPlane M) (isMorita_bimodPlane N)
    ((centeredPlaneHomFunctor M N).map η)
    (isIsoDiag_centeredPlaneHom η)

/-- An identity transformation gives the identity. -/
theorem fourCell_id (f : M ⟶ N) : fourCell (𝟙 f) = 𝟙 (threeCell f) := by
  refine Eq.trans ?_ (planeIconHom_id (isMorita_bimodPlane M) (isMorita_bimodPlane N))
  unfold fourCell
  congr 1
  exact (centeredPlaneHomFunctor M N).map_id f

/-- A composite of transformations gives the composite. -/
theorem fourCell_comp {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h) :
    fourCell (η ≫ θ) = fourCell η ≫ fourCell θ := by
  refine Eq.trans ?_ (planeIconHom_comp (isMorita_bimodPlane M) (isMorita_bimodPlane N) _ _ _ _)
  unfold fourCell
  congr 1
  exact (centeredPlaneHomFunctor M N).map_comp η θ

/-- The string of a centered functor runs between the squares of its source and target along
degenerate sides. -/
theorem threeCell_faces (f : M ⟶ N) :
    ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj (threeCell f) = twoCell M ∧
      ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj (threeCell f) = twoCell N ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 1).obj (threeCell f) =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell C) ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 1).obj (threeCell f) =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.σ 0)).obj (oneCell D) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 1).obj (threeCell f) =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 1).obj (threeCell f) =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B)) :=
  ⟨restrS_planeHomObj_source _ _ _, restrS_planeHomObj_target _ _ _,
    (restrQ_planeHomObj_eq _ _ _ _ (isMorita_onePlane C) (bimodPlane_source M)
      (bimodPlane_source N) (centeredPlaneHomFunctor_source f)).trans (restrS_planeObj _ _).symm,
    (restrQ_planeHomObj_eq _ _ _ _ (isMorita_onePlane D) (bimodPlane_target M)
      (bimodPlane_target N) (centeredPlaneHomFunctor_target f)).trans (restrS_planeObj _ _).symm,
    (restrP_planeHomObj_eq _ _ _ _ (isMorita_objPlane A _) (bimodPlane_left M)
      (bimodPlane_left N) (centeredPlaneHomFunctor_left f)).trans
      ((congrArg ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
        (restrQ_objCell A)).trans (restrS_planeObj _ _)).symm,
    (restrP_planeHomObj_eq _ _ _ _ (isMorita_objPlane B _) (bimodPlane_right M)
      (bimodPlane_right N) (centeredPlaneHomFunctor_right f)).trans
      ((congrArg ((moritaGrids k).restrS 1 0 1 (SimplexCategory.σ 0)).obj
        (restrQ_objCell B)).trans (restrS_planeObj _ _)).symm⟩

/-- The morphism of strings of a transformation fixes all ends. -/
theorem fourCell_fixesEnds {f g : M ⟶ N} (η : f ⟶ g) : FixesEnds (fourCell η) := by
  obtain ⟨s₁, s₀, q₁, q₀, p₁, p₀⟩ := threeCell_faces f
  obtain ⟨s₁', s₀', q₁', q₀', p₁', p₀'⟩ := threeCell_faces g
  refine fixesEnds_of_edge (C := moritaGridCondition k)
    (fun β ↦ by fin_cases β <;> exact ⟨_, rfl⟩) _ ?_ ?_ ?_ (fun i ↦ ?_) fun i ↦ ?_
  · exact Fin.forall_fin_two.2 ⟨p₀.trans p₀'.symm, p₁.trans p₁'.symm⟩
  · exact Fin.forall_fin_two.2 ⟨q₀.trans q₀'.symm, q₁.trans q₁'.symm⟩
  · exact Fin.forall_fin_two.2 ⟨s₀.trans s₀'.symm, s₁.trans s₁'.symm⟩
  · exact (heq_of_eq (congrArg _ (GridHom.ofPoint_app (F := GridHom.ofPlaneHom _)
      (G := GridHom.ofPlaneHom _) ((centeredPlaneHomFunctor M N).map η)))).trans
        ((fixesSquare_centeredPlaneHomFunctor η).fixesP i)
  · exact (heq_of_eq (congrArg _ (GridHom.ofPoint_app (F := GridHom.ofPlaneHom _)
      (G := GridHom.ofPlaneHom _) ((centeredPlaneHomFunctor M N).map η)))).trans
        ((fixesSquare_centeredPlaneHomFunctor η).fixesQ i)

end Functors

variable (k)

/-- The cells of the whole of `BrTens` in strings of Morita grids. -/
def topLabels : CellLabels4 (⊤ : PrTensor.SubBrTens k) (moritaGrids k) where
  obj X := objCell X.1
  one C := oneCell C.1
  one_faces C := oneCell_faces C.1
  two M := twoCell M.1
  two_faces M := twoCell_faces M.1
  three F := threeCell F.1
  three_faces F := threeCell_faces F.1
  four η := fourCell η
  four_id F := fourCell_id F.1
  four_comp η θ := fourCell_comp η θ
  four_fixesEnds η := fourCell_fixesEnds η

end BraidedDualizability.BrTensModel

end
