import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd
import Canon.BraidedDualizability.BrFus.Proofs.Closure.MultifusionOfInd
import Canon.PrTensor.Presentation.Proofs.Model.BimoduleCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectCells
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentredPlaneSides
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionGrid

/-!
# Codes of the cells of `BrFus`

A tensor category, a central algebra or a bimodule category is a cell of `BrFus` exactly when
its code is fusion, multifusion or finite semisimple, and the plane of a braided tensor category
is fusion exactly when the category is an object of `BrFus`.

## Main results

* `BraidedDualizability.BrTensModel.Cut.isFusion_code_iff`, `Cut.isMultifusion_code_iff`,
  `Cut.isFinSemisimple_code_iff`.
* `BraidedDualizability.BrTensModel.isFusion_objPlane_iff`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k]

namespace Cut

variable (S : Canon.TensorCat.{u, u, u + 1} k)

/-- The code of a tensor category is fusion exactly when the category is. -/
theorem isFusion_code_iff : IsFusion k (TensorCat.code S).Obj ↔ IsFusion k S.carrier := by
  have := (TensorCat.isCocontinuousLinear_encode S).additive
  have := (TensorCat.isCocontinuousLinear_encode S).linear
  have : (TensorCat.encode S).IsEquivalence :=
    inferInstanceAs (TensorCat.codeEquivalence S).inverse.IsEquivalence
  exact ⟨fun h ↦ h.of_functor (TensorCat.decode S) S.preservesColimits_tensorLeft
      S.preservesColimits_tensorRight,
    fun h ↦ h.of_functor (TensorCat.encode S) inferInstance inferInstance⟩

/-- The code of a tensor category is multifusion exactly when the category is. -/
theorem isMultifusion_code_iff :
    IsMultifusion k (TensorCat.code S).Obj ↔ IsMultifusion k S.carrier := by
  have := (TensorCat.isCocontinuousLinear_encode S).additive
  have := (TensorCat.isCocontinuousLinear_encode S).linear
  have : (TensorCat.encode S).IsEquivalence :=
    inferInstanceAs (TensorCat.codeEquivalence S).inverse.IsEquivalence
  exact ⟨fun h ↦ h.of_functor (TensorCat.decode S) S.preservesColimits_tensorLeft
      S.preservesColimits_tensorRight,
    fun h ↦ h.of_functor (TensorCat.encode S) inferInstance inferInstance⟩

/-- The code of a bimodule category is finite semisimple exactly when the category is. -/
theorem isFinSemisimple_code_iff {T : Canon.TensorCat.{u, u, u + 1} k}
    (M : Canon.TensorCatBimodule S T) :
    IsFinSemisimple k (TensorCatBimodule.code M).Obj ↔ IsFinSemisimple k M.carrier :=
  ⟨fun h ↦ h.of_functor (TensorCatBimodule.codeEquivalence M).functor,
    fun h ↦ h.of_functor (TensorCatBimodule.codeEquivalence M).symm.functor⟩

section Point

attribute [local instance] Collage.monoidal Collage.monoidalPreadditive Collage.monoidalLinear

variable (A : PrCode k) [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The identity into the point of the collage of a code. -/
def toPoint (i : Fin 1) : A.Obj ⥤ (Collage.point A).Cell i i le_rfl := 𝟭 A.Obj

/-- The identity is an equivalence. -/
instance (i : Fin 1) :
    (toPoint A i).IsEquivalence :=
  inferInstanceAs (𝟭 A.Obj).IsEquivalence

/-- The identity is additive. -/
instance (i : Fin 1) :
    (toPoint A i).Additive :=
  inferInstanceAs (𝟭 A.Obj).Additive

/-- The identity is linear. -/
instance (i : Fin 1) :
    Functor.Linear k (toPoint A i) :=
  inferInstanceAs (Functor.Linear k (𝟭 A.Obj))

/-- The identity into the point of the collage of a code is monoidal. -/
@[implicit_reducible]
noncomputable def toPointMonoidal (i : Fin 1) : (toPoint A i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ A.Obj)
      μIso := fun X Y ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : A.Obj) ↦ by
        change 𝟙 _ ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun (X : A.Obj) ↦ by
        change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun (X : A.Obj) ↦ by
        change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- The identity out of the point of the collage of a code. -/
def fromPoint (i : Fin 1) : (Collage.point A).Cell i i le_rfl ⥤ A.Obj := 𝟭 A.Obj

/-- The identity is an equivalence. -/
instance (i : Fin 1) :
    (fromPoint A i).IsEquivalence :=
  inferInstanceAs (𝟭 A.Obj).IsEquivalence

/-- The identity is additive. -/
instance (i : Fin 1) :
    (fromPoint A i).Additive :=
  inferInstanceAs (𝟭 A.Obj).Additive

/-- The identity is linear. -/
instance (i : Fin 1) :
    Functor.Linear k (fromPoint A i) :=
  inferInstanceAs (Functor.Linear k (𝟭 A.Obj))

/-- The identity out of the point of the collage of a code is monoidal. -/
@[implicit_reducible]
noncomputable def fromPointMonoidal (i : Fin 1) : (fromPoint A i).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ A.Obj)
      μIso := fun X Y ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : A.Obj) ↦ by
        change 𝟙 _ ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun (X : A.Obj) ↦ by
        change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun (X : A.Obj) ↦ by
        change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- The points of the collage of a monoidal code are fusion exactly when the code is. -/
theorem fusionAt_point_iff (i : Fin 1) : FusionAt (Collage.point A) i ↔ IsFusion k A.Obj :=
  ⟨fun h ↦
    let _ := fromPointMonoidal A i
    IsFusion.of_functor (fromPoint A i)
      inferInstance inferInstance h,
   fun h ↦
    let _ := toPointMonoidal A i
    IsFusion.of_functor (toPoint A i)
      (preservesColimits_tensorLeft _ i) (preservesColimits_tensorRight _ i) h⟩

/-- The points of the collage of a monoidal code are multifusion exactly when the code is. -/
theorem multifusionAt_point_iff (i : Fin 1) :
    MultifusionAt (Collage.point A) i ↔ IsMultifusion k A.Obj :=
  ⟨fun h ↦
    let _ := fromPointMonoidal A i
    IsMultifusion.of_functor (fromPoint A i)
      inferInstance inferInstance h,
   fun h ↦
    let _ := toPointMonoidal A i
    IsMultifusion.of_functor (toPoint A i)
      (preservesColimits_tensorLeft _ i) (preservesColimits_tensorRight _ i) h⟩

variable [BraidedCategory A.Obj] (Q : Type) [Preorder Q]

/-- The identity into a point of a column of a constant plane. -/
def toColumn (i j : Fin 1) (h : i ≤ j) (p : Q) :
    A.Obj ⥤ ((braidedPlane A Q).col i j h).Cell p p le_rfl := 𝟭 A.Obj

/-- The identity is an equivalence. -/
instance (i j : Fin 1) (h : i ≤ j) (p : Q) :
    (toColumn A Q i j h p).IsEquivalence :=
  inferInstanceAs (𝟭 A.Obj).IsEquivalence

/-- The identity is additive. -/
instance (i j : Fin 1) (h : i ≤ j) (p : Q) :
    (toColumn A Q i j h p).Additive :=
  inferInstanceAs (𝟭 A.Obj).Additive

/-- The identity is linear. -/
instance (i j : Fin 1) (h : i ≤ j) (p : Q) :
    Functor.Linear k (toColumn A Q i j h p) :=
  inferInstanceAs (Functor.Linear k (𝟭 A.Obj))

/-- The identity into a point of a column of a constant plane is monoidal. -/
@[implicit_reducible]
noncomputable def toColumnMonoidal (i j : Fin 1) (h : i ≤ j) (p : Q) :
    (toColumn A Q i j h p).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ A.Obj)
      μIso := fun X Y ↦ Iso.refl _
      μIso_hom_natural_left := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun (X Y Z : A.Obj) ↦ by
        change 𝟙 _ ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun (X : A.Obj) ↦ by
        change (λ_ X).hom = 𝟙 _ ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp
      right_unitality := fun (X : A.Obj) ↦ by
        change (ρ_ X).hom = X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp }

/-- The columns of the constant plane of a fusion code have fusion points. -/
theorem fusionAt_column {i j : Fin 1} (h : i ≤ j) (p : Q) (hA : IsFusion k A.Obj) :
    FusionAt ((braidedPlane A Q).col i j h) p :=
  let _ := toColumnMonoidal A Q i j h p
  IsFusion.of_functor (toColumn A Q i j h p)
    (preservesColimits_tensorLeft _ p) (preservesColimits_tensorRight _ p) hA

/-- The constant plane of a fusion code is fusion. -/
theorem isFusion_braidedPlane (hA : IsFusion k A.Obj) : (braidedPlane A Q).IsFusion where
  cell _ _ _ _ _ _ := hA.isMultifusion.isFinSemisimple
  rowPoint i _ _ _ := (multifusionAt_point_iff A i).2 hA.isMultifusion
  colPoint _ _ h p := (fusionAt_column A Q h p hA).multifusionAt
  point i _ := (fusionAt_point_iff A i).2 hA
  point' _ p := fusionAt_column A Q le_rfl p hA

end Point

end Cut

open Cut

/-- The plane of a braided tensor category is fusion exactly when it is an object of `BrFus`. -/
theorem isFusion_objPlane_iff (X : PrTensor.BrTensCat k) (Q : Type) [Preorder Q] [Nonempty Q] :
    (objPlane X Q).IsFusion ↔ PrTensor.SubBrTens.IsBrFus.IsObj X := by
  rw [Closure.isObj_iff]
  exact ⟨fun h ↦ (isFusion_code_iff (tens X.toTensCat)).1
      ((fusionAt_point_iff _ 0).1 (h.point 0 (Classical.arbitrary Q))),
    fun h ↦ isFusion_braidedPlane (TensorCat.code (tens X.toTensCat)) Q
      ((isFusion_code_iff (tens X.toTensCat)).2 h)⟩

end BraidedDualizability.BrTensModel

namespace BraidedDualizability.BrTensModel

open Canon TensModel Cut

namespace CentredCollage

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {A A' : PrCode k}
  [MonoidalCategory A.Obj] [BraidedCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory A'.Obj] [BraidedCategory A'.Obj] [MonoidalPreadditive A'.Obj]
  [MonoidalLinear k A'.Obj] [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A'.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  (M : CentredCollage k Q A.Obj A'.Obj)

/-- The column of the edge of the plane of a centred collage is the collage. -/
theorem toPlane_col : M.toPlane.col 0 1 (Fin.zero_le 1) = M.collage :=
  rfl

/-- The plane of a centred collage with fusion acting categories is fusion exactly when the cells
of the collage are finite semisimple and its points multifusion. -/
theorem isFusion_toPlane_iff (hA : IsFusion k A.Obj) (hA' : IsFusion k A'.Obj) :
    M.toPlane.IsFusion ↔ (∀ p q g, IsFinSemisimple k (M.collage.Cell p q g)) ∧
      ∀ p, MultifusionAt M.collage p := by
  refine ⟨fun h ↦ ⟨fun p q g ↦ h.cell 0 1 (Fin.zero_le 1) p q g,
    fun p ↦ M.toPlane_col ▸ h.colPoint 0 1 (Fin.zero_le 1) p⟩, fun ⟨hc, hp⟩ ↦ ?_⟩
  have h₀ : (M.toPlane.restrict (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 1) 0).toOrderHom OrderHom.id).IsFusion :=
    M.toPlane_source ▸ isFusion_braidedPlane A Q hA
  have h₁ : (M.toPlane.restrict (SimplexCategory.const (SimplexCategory.mk 0)
      (SimplexCategory.mk 1) 1).toOrderHom OrderHom.id).IsFusion :=
    M.toPlane_target ▸ isFusion_braidedPlane A' Q hA'
  refine ⟨fun i j h p q g ↦ ?_, fun i p q g ↦ ?_, fun i j h p ↦ ?_, fun i p ↦ ?_, fun i p ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [h₀.cell 0 0 le_rfl p q g, hc p q g, h₁.cell 0 0 le_rfl p q g]
  · fin_cases i
    exacts [h₀.rowPoint 0 p q g, h₁.rowPoint 0 p q g]
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [h₀.colPoint 0 0 le_rfl p, M.toPlane_col.symm ▸ hp p, h₁.colPoint 0 0 le_rfl p]
  · fin_cases i
    exacts [h₀.point 0 p, h₁.point 0 p]
  · fin_cases i
    exacts [h₀.point' 0 p, h₁.point' 0 p]

end CentredCollage

end BraidedDualizability.BrTensModel
