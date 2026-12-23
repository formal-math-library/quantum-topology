import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneTriangles

/-!
# Composites of centered functors and horizontal composites of transformations

The triangle of two centered functors and their composite is a string of length two of squares
with the strings of the three functors as faces and degenerate sides; horizontal composites of
transformations are morphisms of these strings fixing the sides.

## Main definitions

* `BraidedDualizability.BrTensModel.threeCompCell`: the triangle.

## Main results

* `BraidedDualizability.BrTensModel.threeCompCell_faces`: its faces.
* `BraidedDualizability.BrTensModel.exists_fourWhiskerCell`: horizontal composition.
-/

noncomputable section

open CategoryTheory Bicategory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {M N L : PrTensor.CenteredBimod C D}

/-- The string of length two of two centered functors and their composite. -/
def threeCompCell (f : M ⟶ N) (g : N ⟶ L) : (moritaGrids k).cat 1 1 1 2 :=
  planeCompObj (F := (centeredPlaneHomFunctor M N).obj f) (G := (centeredPlaneHomFunctor N L).obj g)
    (H := (centeredPlaneHomFunctor M L).obj (f ≫ g)) (isMorita_bimodPlane M) (isMorita_bimodPlane N)
    (isMorita_bimodPlane L) (centeredPlaneHomComp f g)

/-- The triangle of two centered functors has their strings and that of the composite as faces
and degenerate sides. -/
theorem threeCompCell_faces (f : M ⟶ N) (g : N ⟶ L) :
    ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 2)).obj (threeCompCell f g) = threeCell f ∧
      ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj (threeCompCell f g) = threeCell g ∧
      ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj (threeCompCell f g) =
        threeCell (f ≫ g) ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 1) 2).obj (threeCompCell f g) =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (oneCell C) ∧
      ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ 0) 2).obj (threeCompCell f g) =
        ((moritaGrids k).restrS 1 1 0 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (oneCell D) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 1) 1 2).obj (threeCompCell f g) =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell A)) ∧
      ((moritaGrids k).restrP 1 (SimplexCategory.δ 0) 1 2).obj (threeCompCell f g) =
        ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (((moritaGrids k).restrQ 1 0 (SimplexCategory.σ 0) 0).obj (objCell B)) := by
  refine ⟨restrS_planeCompObj_two _ _ _ _, restrS_planeCompObj_zero _ _ _ _,
    restrS_planeCompObj_one _ _ _ _, ?_, ?_, ?_, ?_⟩
  · refine (restrQ_planeCompObj_eq _ _ _ _ (SimplexCategory.δ (1 : Fin 2)) (isMorita_onePlane C)
      (bimodPlane_source M) (bimodPlane_source N) (bimodPlane_source L)
      (centeredPlaneHomFunctor_source f)
      (centeredPlaneHomFunctor_source g) (centeredPlaneHomFunctor_source (f ≫ g)) fun {s t} e {i j}
      h X ↦ ?_).trans
        (restrS_constString (C := moritaGridCondition k) _ _).symm
    fin_cases s; fin_cases t
    refine (heq_cellApp_centeredPlaneHomComp_ends f g 0 h X).trans ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl
  · refine (restrQ_planeCompObj_eq _ _ _ _ (SimplexCategory.δ (0 : Fin 2)) (isMorita_onePlane D)
      (bimodPlane_target M) (bimodPlane_target N) (bimodPlane_target L)
      (centeredPlaneHomFunctor_target f)
      (centeredPlaneHomFunctor_target g) (centeredPlaneHomFunctor_target (f ≫ g)) fun {s t} e {i j}
      h X ↦ ?_).trans
        (restrS_constString (C := moritaGridCondition k) _ _).symm
    fin_cases s; fin_cases t
    refine (heq_cellApp_centeredPlaneHomComp_ends f g 1 h X).trans ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl
  · refine (restrP_planeCompObj_eq _ _ _ _ (SimplexCategory.δ (1 : Fin 2))
      (isMorita_objPlane A (Fin 2)) (bimodPlane_left M) (bimodPlane_left N) (bimodPlane_left L)
      (centeredPlaneHomFunctor_left f) (centeredPlaneHomFunctor_left g)
      (centeredPlaneHomFunctor_left (f ≫ g))
      fun {s t} e {i j} h X ↦ ?_).trans
        ((congrArg ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (restrQ_objCell A)).trans (restrS_constString (C := moritaGridCondition k) _ _)).symm
    fin_cases i; fin_cases j
    exact (heq_cellApp_centeredPlaneHomComp_sides f g e 0 X).trans HEq.rfl
  · refine (restrP_planeCompObj_eq _ _ _ _ (SimplexCategory.δ (0 : Fin 2))
      (isMorita_objPlane B (Fin 2)) (bimodPlane_right M) (bimodPlane_right N) (bimodPlane_right L)
      (centeredPlaneHomFunctor_right f) (centeredPlaneHomFunctor_right g)
      (centeredPlaneHomFunctor_right (f ≫ g))
      fun {s t} e {i j} h X ↦ ?_).trans
        ((congrArg ((moritaGrids k).restrS 1 0 1 (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj
          (restrQ_objCell B)).trans (restrS_constString (C := moritaGridCondition k) _ _)).symm
    fin_cases i; fin_cases j
    exact (heq_cellApp_centeredPlaneHomComp_sides f g e 1 X).trans HEq.rfl

/-- The icon of a transformation has identity components at the two braided categories. -/
theorem heq_cellApp_bimodPlaneHom_sides {f f' : M ⟶ N} (η : f ⟶ f') {s t : Fin 2} (e : s ≤ t)
    (i : Fin 2) (X) :
    HEq (PlaneHom.Icon.cellApp ((centeredPlaneHomFunctor M N).map η) e (le_refl i) X)
      (𝟙 ((((centeredPlaneHomFunctor M N).obj f).box e (le_refl i)).obj X)) := by
  fin_cases i <;> exact HEq.rfl

/-- The icon of a transformation has identity components at the two central algebras. -/
theorem heq_cellApp_bimodPlaneHom_ends {f f' : M ⟶ N} (η : f ⟶ f') (s : Fin 2) {i j : Fin 2}
    (h : i ≤ j) (X) :
    HEq (PlaneHom.Icon.cellApp ((centeredPlaneHomFunctor M N).map η) (le_refl s) h X)
      (𝟙 ((((centeredPlaneHomFunctor M N).obj f).box (le_refl s) h).obj X)) := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | exact HEq.rfl

/-- Transformations compose horizontally along a centered bimodule category, fixing the sides. -/
theorem exists_fourWhiskerCell {f f' : M ⟶ N} {g g' : N ⟶ L} (η : f ⟶ f') (θ : g ⟶ g') :
    ∃ v : threeCompCell f g ⟶ threeCompCell f' g', FixesP v ∧ FixesQ v ∧
      HEq (((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 2)).map v) (fourCell η) ∧
      HEq (((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).map v) (fourCell θ) ∧
      HEq (((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).map v)
        (fourCell ((η ▷ g) ≫ (f' ◁ θ))) := by
  obtain ⟨-, -, -, q₁, q₀, p₁, p₀⟩ := threeCompCell_faces f g
  obtain ⟨-, -, -, q₁', q₀', p₁', p₀'⟩ := threeCompCell_faces f' g'
  refine ⟨planeCompMap (isMorita_bimodPlane M) (isMorita_bimodPlane N) (isMorita_bimodPlane L)
      ((centeredPlaneHomFunctor M N).map η) ((centeredPlaneHomFunctor N L).map θ)
      ((centeredPlaneHomFunctor M L).map ((η ▷ g) ≫ (f' ◁ θ))) (centeredPlaneHomComp_whisker η θ)
      (isIsoDiag_centeredPlaneHom η) (isIsoDiag_centeredPlaneHom θ), ?_, ?_,
    restrS_planeCompMap_two _ _ _ _ _ _ _ _ _, restrS_planeCompMap_zero _ _ _ _ _ _ _ _ _,
    restrS_planeCompMap_one _ _ _ _ _ _ _ _ _ (isIsoDiag_centeredPlaneHom _)⟩
  · refine Fin.forall_fin_two.2 ⟨⟨p₀.trans p₀'.symm, eq_eqToHom_of_heq_id _ ?_⟩,
      ⟨p₁.trans p₁'.symm, eq_eqToHom_of_heq_id _ ?_⟩⟩
    · exact restrictStrings_planeCompMap_heq_id _ _ _ _ _ _ _ _ _
        (SimplexCategory.δ (0 : Fin 2)).toOrderHom OrderHom.id (p₀.trans p₀'.symm)
        (bimodPlane_right M) (bimodPlane_right N) (bimodPlane_right L)
        (centeredPlaneHomFunctor_right f)
        (centeredPlaneHomFunctor_right f') (centeredPlaneHomFunctor_right g)
        (centeredPlaneHomFunctor_right g')
        (centeredPlaneHomFunctor_right (f ≫ g)) (centeredPlaneHomFunctor_right (f' ≫ g'))
        (fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides η e 1 X)
        (fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides θ e 1 X)
        fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides _ e 1 X
    · exact restrictStrings_planeCompMap_heq_id _ _ _ _ _ _ _ _ _
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom OrderHom.id (p₁.trans p₁'.symm)
        (bimodPlane_left M) (bimodPlane_left N) (bimodPlane_left L) (centeredPlaneHomFunctor_left f)
        (centeredPlaneHomFunctor_left f') (centeredPlaneHomFunctor_left g)
        (centeredPlaneHomFunctor_left g')
        (centeredPlaneHomFunctor_left (f ≫ g)) (centeredPlaneHomFunctor_left (f' ≫ g'))
        (fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides η e 0 X)
        (fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides θ e 0 X)
        fun e i j h X ↦ by
          fin_cases i; fin_cases j; exact heq_cellApp_bimodPlaneHom_sides _ e 0 X
  · refine Fin.forall_fin_two.2 ⟨⟨q₀.trans q₀'.symm, eq_eqToHom_of_heq_id _ ?_⟩,
      ⟨q₁.trans q₁'.symm, eq_eqToHom_of_heq_id _ ?_⟩⟩
    · exact restrictStrings_planeCompMap_heq_id _ _ _ _ _ _ _ _ _
        OrderHom.id (SimplexCategory.δ (0 : Fin 2)).toOrderHom (q₀.trans q₀'.symm)
        (bimodPlane_target M) (bimodPlane_target N) (bimodPlane_target L)
        (centeredPlaneHomFunctor_target f)
        (centeredPlaneHomFunctor_target f') (centeredPlaneHomFunctor_target g)
        (centeredPlaneHomFunctor_target g')
        (centeredPlaneHomFunctor_target (f ≫ g)) (centeredPlaneHomFunctor_target (f' ≫ g'))
        (fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends η 1 h X)
        (fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends θ 1 h X)
        fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends _ 1 h X
    · exact restrictStrings_planeCompMap_heq_id _ _ _ _ _ _ _ _ _
        OrderHom.id (SimplexCategory.δ (1 : Fin 2)).toOrderHom (q₁.trans q₁'.symm)
        (bimodPlane_source M) (bimodPlane_source N) (bimodPlane_source L)
        (centeredPlaneHomFunctor_source f)
        (centeredPlaneHomFunctor_source f') (centeredPlaneHomFunctor_source g)
        (centeredPlaneHomFunctor_source g')
        (centeredPlaneHomFunctor_source (f ≫ g)) (centeredPlaneHomFunctor_source (f' ≫ g'))
        (fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends η 0 h X)
        (fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends θ 0 h X)
        fun {s t} e {i j} h X ↦ by
          fin_cases s; fin_cases t; exact heq_cellApp_bimodPlaneHom_ends _ 0 h X

end BraidedDualizability.BrTensModel

end
