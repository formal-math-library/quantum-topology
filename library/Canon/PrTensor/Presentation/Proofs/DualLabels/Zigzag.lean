import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Zigzag
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFus.Proofs.Closure.ExistenceProducts
import Canon.PrTensor.Presentation.Proofs.DualLabels.Labels

/-!
# Zigzags of labelled reverses, and their exact pairings

For labels by a sub-4-category with the braiding reverses, the labelled evaluation and
coevaluation of an object and its reverse exchange the labelled points and copoints up to a
scalar, so their zigzags fix the labelled point and copoint.
When the left zigzag has a labelled inverse and the right one is invertible, they give an exact
pairing whose unit and counit are again labelled.

* `BraidedDualizability.DualLabels.Labels.zigzag_equations`, `zigzags_fix`
* `BraidedDualizability.DualLabels.Labels.exists_exactPairing`
-/

universe w' w v u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.DualLabels.Labels

variable {k : Type u} [Field k] {R : SubBrTens k} {C : Type w} [Category.{w'} C]
  [MonoidalCategory C] (L : Labels R C) (hR : HasBopCells R) {X W W' : R.Obj}
  (π : BrTensCat.Product X.1 (bopObj hR X).1 W.1) (ρ : BrTensCat.Product (bopObj hR X).1 X.1 W'.1)

/-- The labelled evaluation and coevaluation exchange the labelled points and copoints, up to one
scalar. -/
theorem zigzag_equations : ∃ z : 𝟙_ C ≅ 𝟙_ C,
    L.obj X ◁ (L.vectIso.hom ≫ L.point hR (bopObj hR X)) ≫ L.counit hR π =
      (ρ_ (L.obj X)).hom ≫ (L.copoint hR X ≫ L.vectIso.inv) ≫ z.hom ∧
    (L.vectIso.hom ≫ L.point hR X) ▷ L.obj (bopObj hR X) ≫ L.counit hR π =
      (λ_ (L.obj (bopObj hR X))).hom ≫ (L.copoint hR (bopObj hR X) ≫ L.vectIso.inv) ≫ z.hom ∧
    L.unit hR ρ ≫ L.obj (bopObj hR X) ◁ (L.copoint hR X ≫ L.vectIso.inv) =
      z.inv ≫ (L.vectIso.hom ≫ L.point hR (bopObj hR X)) ≫
        (ρ_ (L.obj (bopObj hR X))).inv ∧
    L.unit hR ρ ≫ (L.copoint hR (bopObj hR X) ≫ L.vectIso.inv) ▷ L.obj X =
      z.inv ≫ (L.vectIso.hom ≫ L.point hR X) ≫ (λ_ (L.obj X)).inv := by
  let V : R.Obj := ⟨BrTensCat.vect k, R.obj_vect⟩
  let Y : R.Obj := bopObj hR X
  let ν := L.vectIso
  obtain ⟨UX, hUX⟩ := exists_brRightUnitProduct X.1
  obtain ⟨UY, hUY⟩ := exists_brRightUnitProduct Y.1
  obtain ⟨LX, hLX⟩ := exists_brLeftUnitProduct X.1
  obtain ⟨LY, hLY⟩ := exists_brLeftUnitProduct Y.1
  obtain ⟨UV, -⟩ := exists_brRightUnitProduct (BrTensCat.vect k)
  let EV : R.One W V := ⟨evaluation π, hR.one_of_toTensCat_eq X.2 W.2 V.2 rfl⟩
  let CV : R.One V W' := ⟨coevaluation ρ, hR.one_of_toTensCat_eq X.2 V.2 W'.2 rfl⟩
  let D₁ : R.One X W := ⟨algBack (Objects.restrictSource (Canon.CentralAlgebra.id (br W.1))
    (Objects.inFst π) (Objects.isCocontinuousLinear_inFst π)),
    hR.one_of_toTensCat_eq W.2 X.2 W.2 rfl⟩
  let D₂ : R.One Y W := ⟨algBack (Objects.restrictSource (Canon.CentralAlgebra.id (br W.1))
    (Objects.inSnd π) (Objects.isCocontinuousLinear_inSnd π)),
    hR.one_of_toTensCat_eq W.2 Y.2 W.2 rfl⟩
  let D₃ : R.One W' Y := ⟨algBack (Objects.restrictTarget (Canon.CentralAlgebra.id (br W'.1))
    (Objects.inFst ρ) (Objects.isCocontinuousLinear_inFst ρ)),
    hR.one_of_toTensCat_eq W'.2 W'.2 Y.2 rfl⟩
  let D₄ : R.One W' X := ⟨algBack (Objects.restrictTarget (Canon.CentralAlgebra.id (br W'.1))
    (Objects.inSnd ρ) (Objects.isCocontinuousLinear_inSnd ρ)),
    hR.one_of_toTensCat_eq W'.2 W'.2 X.2 rfl⟩
  have hpX : L.arr D₁ ≫ L.arr EV = L.copoint hR X := by
    obtain ⟨i⟩ := Objects.evaluation_inFst π
    obtain ⟨c⟩ := Objects.exists_composite_source (Objects.inFst π)
      (Objects.isCocontinuousLinear_inFst π) (evaluation π) i
    exact L.arr_composite c
  have hpY : L.arr D₂ ≫ L.arr EV = L.copoint hR Y := by
    obtain ⟨i⟩ := Objects.evaluation_inSnd π
    obtain ⟨c⟩ := Objects.exists_composite_source (Objects.inSnd π)
      (Objects.isCocontinuousLinear_inSnd π) (evaluation π) i
    exact L.arr_composite c
  have hqY : L.arr CV ≫ L.arr D₃ = L.point hR Y := by
    obtain ⟨i⟩ := Objects.coevaluation_inFst ρ
    obtain ⟨c⟩ := Objects.exists_composite_target (Objects.inFst ρ)
      (Objects.isCocontinuousLinear_inFst ρ) (coevaluation ρ) i
    exact L.arr_composite c
  have hqX : L.arr CV ≫ L.arr D₄ = L.point hR X := by
    obtain ⟨i⟩ := Objects.coevaluation_inSnd ρ
    obtain ⟨c⟩ := Objects.exists_composite_target (Objects.inSnd ρ)
      (Objects.isCocontinuousLinear_inSnd ρ) (coevaluation ρ) i
    exact L.arr_composite c
  let z := Objects.unitScalar ν (L.productIso (X := V) (Y := V) (Z := V) UV)
  have h₁ : L.obj X ◁ (ν.hom ≫ L.point hR Y) ≫ L.counit hR π =
      (ρ_ (L.obj X)).hom ≫ (L.copoint hR X ≫ ν.inv) ≫ z.hom := by
    obtain ⟨c⟩ := Objects.product_id_point π hUX
    obtain ⟨d⟩ := Objects.product_copoint_vect (U := UX) (V := UV)
    have hc := L.productIso_naturality (X₁ := X) (X₂ := V) (X := X) (Y₁ := X) (Y₂ := Y) (Y := W)
      (D := ⟨_, R.one_regular X.2⟩) (E := ⟨_, hR.one_of_toTensCat_eq Y.2 V.2 Y.2 rfl⟩) (F := D₁) c
    have hd := L.productIso_naturality (X₁ := X) (X₂ := V) (X := X) (Y₁ := V) (Y₂ := V) (Y := V)
      (D := ⟨_, hR.one_of_toTensCat_eq X.2 X.2 V.2 rfl⟩) (E := ⟨_, R.one_regular V.2⟩)
      (F := ⟨_, hR.one_of_toTensCat_eq X.2 X.2 V.2 rfl⟩) d
    rw [L.arr_regular] at hc hd
    simp only [counit]
    rw [reassoc_of% (Objects.right_square ν hc), reassoc_of% hpX]
    exact Objects.copoint_right ν hd
  have h₂ : (ν.hom ≫ L.point hR X) ▷ L.obj Y ≫ L.counit hR π =
      (λ_ (L.obj Y)).hom ≫ (L.copoint hR Y ≫ ν.inv) ≫ z.hom := by
    obtain ⟨c⟩ := Objects.product_point_id π hLY
    obtain ⟨d⟩ := Objects.product_vect_copoint (W := LY) (V := UV)
    have hc := L.productIso_naturality (X₁ := V) (X₂ := Y) (X := Y) (Y₁ := X) (Y₂ := Y) (Y := W)
      (D := ⟨_, hR.one_of_toTensCat_eq X.2 V.2 X.2 rfl⟩) (E := ⟨_, R.one_regular Y.2⟩) (F := D₂) c
    have hd := L.productIso_naturality (X₁ := V) (X₂ := Y) (X := Y) (Y₁ := V) (Y₂ := V) (Y := V)
      (D := ⟨_, R.one_regular V.2⟩) (E := ⟨_, hR.one_of_toTensCat_eq Y.2 Y.2 V.2 rfl⟩)
      (F := ⟨_, hR.one_of_toTensCat_eq Y.2 Y.2 V.2 rfl⟩) d
    rw [L.arr_regular] at hc hd
    simp only [counit]
    rw [reassoc_of% (Objects.left_square ν hc), reassoc_of% hpY]
    exact Objects.copoint_left ν hd
  have h₃ : L.unit hR ρ ≫ L.obj Y ◁ (L.copoint hR X ≫ ν.inv) =
      z.inv ≫ (ν.hom ≫ L.point hR Y) ≫ (ρ_ (L.obj Y)).inv := by
    obtain ⟨c⟩ := Objects.product_id_copoint ρ hUY
    obtain ⟨d⟩ := Objects.product_point_vect (U := UY) (V := UV)
    have hc := L.productIso_naturality (X₁ := Y) (X₂ := X) (X := W') (Y₁ := Y) (Y₂ := V) (Y := Y)
      (D := ⟨_, R.one_regular Y.2⟩) (E := ⟨_, hR.one_of_toTensCat_eq X.2 X.2 V.2 rfl⟩) (F := D₃) c
    have hd := L.productIso_naturality (X₁ := V) (X₂ := V) (X := V) (Y₁ := Y) (Y₂ := V) (Y := Y)
      (D := ⟨_, hR.one_of_toTensCat_eq Y.2 V.2 Y.2 rfl⟩) (E := ⟨_, R.one_regular V.2⟩)
      (F := ⟨_, hR.one_of_toTensCat_eq Y.2 V.2 Y.2 rfl⟩) d
    rw [L.arr_regular] at hc hd
    simp only [unit, Category.assoc]
    rw [Objects.right_square_inv ν hc, reassoc_of% hqY]
    exact (Category.assoc _ _ _).symm.trans ((Objects.point_right ν hd).trans (by simp [z, ν, V]))
  have h₄ : L.unit hR ρ ≫ (L.copoint hR Y ≫ ν.inv) ▷ L.obj X =
      z.inv ≫ (ν.hom ≫ L.point hR X) ≫ (λ_ (L.obj X)).inv := by
    obtain ⟨c⟩ := Objects.product_copoint_id ρ hLX
    obtain ⟨d⟩ := Objects.product_vect_point (W := LX) (V := UV)
    have hc := L.productIso_naturality (X₁ := Y) (X₂ := X) (X := W') (Y₁ := V) (Y₂ := X) (Y := X)
      (D := ⟨_, hR.one_of_toTensCat_eq Y.2 Y.2 V.2 rfl⟩) (E := ⟨_, R.one_regular X.2⟩) (F := D₄) c
    have hd := L.productIso_naturality (X₁ := V) (X₂ := V) (X := V) (Y₁ := V) (Y₂ := X) (Y := X)
      (D := ⟨_, R.one_regular V.2⟩) (E := ⟨_, hR.one_of_toTensCat_eq X.2 V.2 X.2 rfl⟩)
      (F := ⟨_, hR.one_of_toTensCat_eq X.2 V.2 X.2 rfl⟩) d
    rw [L.arr_regular] at hc hd
    simp only [unit, Category.assoc]
    rw [Objects.left_square_inv ν hc, reassoc_of% hqX]
    exact (Category.assoc _ _ _).symm.trans ((Objects.point_left ν hd).trans (by simp [z, ν, V]))
  exact ⟨z, h₁, h₂, h₃, h₄⟩

/-- The zigzags of the labelled evaluation and coevaluation fix the labelled points and
copoints. -/
theorem zigzags_fix :
    (L.point hR X ≫ rightSnake (L.unit hR ρ) (L.counit hR π) = L.point hR X ∧
      rightSnake (L.unit hR ρ) (L.counit hR π) ≫ L.copoint hR X = L.copoint hR X) ∧
    (L.point hR (bopObj hR X) ≫ leftSnake (L.unit hR ρ) (L.counit hR π) =
        L.point hR (bopObj hR X) ∧
      leftSnake (L.unit hR ρ) (L.counit hR π) ≫ L.copoint hR (bopObj hR X) =
        L.copoint hR (bopObj hR X)) := by
  obtain ⟨z, h₁, h₂, h₃, h₄⟩ := L.zigzag_equations hR π ρ
  obtain ⟨r₁, r₂⟩ := zigzag_fixes_right h₁ h₂ h₃ h₄
  obtain ⟨l₁, l₂⟩ := zigzag_fixes_left h₁ h₂ h₃ h₄
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (cancel_epi L.vectIso.hom).1 ((Category.assoc _ _ _).symm.trans r₁)
  · exact (cancel_mono L.vectIso.inv).1 ((Category.assoc _ _ _).trans r₂)
  · exact (cancel_epi L.vectIso.hom).1 ((Category.assoc _ _ _).symm.trans l₁)
  · exact (cancel_mono L.vectIso.inv).1 ((Category.assoc _ _ _).trans l₂)

variable (D : R.One (bopObj hR X) (bopObj hR X))

/-- When a labelled morphism inverts the left zigzag and the right zigzag is invertible, the
labelled coevaluation and a labelled counit form an exact pairing. -/
theorem exists_exactPairing (hD : L.arr D ≫ leftSnake (L.unit hR ρ) (L.counit hR π) = 𝟙 _)
    [IsIso (rightSnake (L.unit hR ρ) (L.counit hR π))] :
    ∃ (E : R.One W ⟨BrTensCat.vect k, R.obj_vect⟩)
      (p : ExactPairing (L.obj (bopObj hR X)) (L.obj X)),
      p.coevaluation' = L.unit hR ρ ∧
        p.evaluation' = (L.productIso π).hom ≫ L.arr E ≫ L.vectIso.inv := by
  obtain ⟨F, hF, ⟨c⟩⟩ := Closure.exists_one_product R π π _ _ (R.one_regular X.2) D.2
  have hn := L.productIso_naturality (D := ⟨_, R.one_regular X.2⟩) (E := D) (F := ⟨F, hF⟩) c
  rw [L.arr_regular, id_tensorHom] at hn
  obtain ⟨E, hE, ⟨d⟩⟩ := Closure.exists_one_composite R F (evaluation π) hF
    (hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect rfl)
  have ha : L.obj X ◁ L.arr D ≫ L.counit hR π =
      (L.productIso π).hom ≫ L.arr ⟨E, hE⟩ ≫ L.vectIso.inv := by
    let EV : R.One W ⟨BrTensCat.vect k, R.obj_vect⟩ :=
      ⟨evaluation π, hR.one_of_toTensCat_eq X.2 W.2 R.obj_vect rfl⟩
    have hc : L.arr (⟨F, hF⟩ : R.One W W) ≫ L.arr EV = L.arr ⟨E, hE⟩ := L.arr_composite d
    rw [counit, reassoc_of% hn, reassoc_of% hc]
  have h₁ : leftSnake (L.unit hR ρ) (L.obj X ◁ L.arr D ≫ L.counit hR π) = 𝟙 _ := by
    rw [leftSnake_comp_whiskerLeft, hD]
  have h₂ : rightSnake (L.unit hR ρ)
      (inv (rightSnake (L.unit hR ρ) (L.counit hR π)) ▷ L.obj (bopObj hR X) ≫ L.counit hR π) =
        𝟙 _ := by
    rw [rightSnake_comp_whiskerRight, IsIso.inv_hom_id]
  have hab := whiskerLeft_leftSnake_comp (L.unit hR ρ) (L.obj X ◁ L.arr D ≫ L.counit hR π)
    (inv (rightSnake (L.unit hR ρ) (L.counit hR π)) ▷ L.obj (bopObj hR X) ≫ L.counit hR π)
  rw [h₁, h₂, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.id_comp] at hab
  rw [hab, ha] at h₂
  rw [ha] at h₁
  refine ⟨⟨E, hE⟩, { coevaluation' := L.unit hR ρ
                     evaluation' := (L.productIso π).hom ≫ L.arr ⟨E, hE⟩ ≫ L.vectIso.inv
                     coevaluation_evaluation' := ?_
                     evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · rw [← cancel_epi (ρ_ (L.obj X)).inv, ← cancel_mono (λ_ (L.obj X)).hom]
    simpa [rightSnake] using h₂
  · rw [← cancel_epi (λ_ (L.obj (bopObj hR X))).inv,
      ← cancel_mono (ρ_ (L.obj (bopObj hR X))).hom]
    simpa [leftSnake] using h₁

end BraidedDualizability.DualLabels.Labels
