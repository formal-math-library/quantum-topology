import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Published2.RibbonValue

/-!
# The value of a coloured ribbon graph: tests

* Every ribbon graph has exactly one value, and isotopic ribbon graphs have the same one.
* The value of a stack is the composite and the value of a juxtaposition is the tensor product: the
  values form a functor that preserves the tensor product.
* The value of a crossing is the braiding, that of a full twist the twist, that of a coupon its
  colour, and that of a circle the dimension of its colour.
-/

namespace Published2.RibbonValueSanity

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB Published2.RibbonValue

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {r : TensorCat.RibbonStructure C} {X Y Z X' Y' : FreeMonoidalCategory (C × Bool)}

/-- Isotopic ribbon graphs have the same values. -/
theorem isValue_congr {D D' : Diagram (boundary X) (boundary Y)} {f : obj X ⟶ obj Y}
    (h : RibbonIsotopy.IsIsotopic D D') : IsValue r D f ↔ IsValue r D' f := by
  constructor
  · rintro ⟨T, E, hE, hD, hf⟩
    exact ⟨T, E, hE, (h.symm _ _).trans _ _ _ hD, hf⟩
  · rintro ⟨T, E, hE, hD, hf⟩
    exact ⟨T, E, hE, h.trans _ _ _ hD, hf⟩

/-- A drawing of an expression has the value of the expression. -/
theorem isValue_of_figure_eq {D : Diagram (boundary X) (boundary Y)} {T : RibbonDiagramB C X Y}
    (h : D.figure = T.figure) : IsValue r D (T.eval r.twist) :=
  ⟨T, D, h, .refl _, rfl⟩

/-- The value of a crossing is the braiding. -/
theorem isValue_crossing {D : Diagram (boundary (X.tensor Y)) (boundary (Y.tensor X))}
    (h : D.figure = (crossing X Y).figure) : IsValue r D (β_ (obj X) (obj Y)).hom :=
  isValue_of_figure_eq h

/-- The value of a full twist is the twist. -/
theorem isValue_twist {D : Diagram (boundary X) (boundary X)} (h : D.figure = (twist X).figure) :
    IsValue r D (r.twist.hom.app (obj X)) :=
  isValue_of_figure_eq h

/-- The value of a coupon is its colour. -/
theorem isValue_coupon {D : Diagram (boundary X) (boundary Y)} {f : obj X ⟶ obj Y}
    (h : D.figure = (coupon X Y f).figure) : IsValue r D f :=
  isValue_of_figure_eq h

/-- The value of a circle coloured by `V` is the dimension of `V`. -/
theorem isValue_circle {D : Diagram (boundary .unit) (boundary .unit)} (V : C)
    (h : D.figure = ((cup V).comp (nestedCap (.of (V, false)))).figure) :
    IsValue r D (TensorCat.ribbonDim r.twist V) := by
  refine Eq.mp (congrArg (IsValue r D) (Eq.symm ?_)) (isValue_of_figure_eq h)
  rw [TensorCat.ribbonDim, TensorCat.ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
  exact congrArg (fun g => η_ V Vᘁ ≫ g ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) (tensorHom_id _ _).symm

variable [Preadditive C] [MonoidalPreadditive C]

/-- The values in terms of the value of a presentation. -/
theorem isValue_iff {D : Diagram (boundary X) (boundary Y)} {f : obj X ⟶ obj Y} :
    IsValue r D f ↔ D.presentedVal r.isRibbon (isCentred_boundary X) (isCentred_boundary Y) =
      (rowEval X).hom ≫ f ≫ (rowEval Y).inv := by
  have key {T : RibbonDiagramB C X Y} {E : Diagram (boundary X) (boundary Y)}
      (hE : E.figure = T.figure) (hD : RibbonIsotopy.IsIsotopic D E) :
      D.presentedVal r.isRibbon (isCentred_boundary X) (isCentred_boundary Y) =
        (rowEval X).hom ≫ T.eval r.twist ≫ (rowEval Y).inv :=
    (Diagram.IsDeformableTo.presentedVal_eq r.isRibbon _ _ hD).trans
      (hasValue_presentedVal r.isRibbon T E hE)
  constructor
  · rintro ⟨T, E, hE, hD, rfl⟩
    exact key hE hD
  · intro h
    obtain ⟨T, E, hE, hD⟩ := D.exists_isDeformableTo_drawn
    refine ⟨T, E, hE, hD, ?_⟩
    rw [key hE hD, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at h
    exact h

/-- **Every ribbon graph has exactly one value.** -/
theorem existsUnique_isValue (D : Diagram (boundary X) (boundary Y)) : ∃! f, IsValue r D f := by
  refine ⟨(rowEval X).inv ≫ D.presentedVal r.isRibbon (isCentred_boundary X)
    (isCentred_boundary Y) ≫ (rowEval Y).hom, ?_, ?_⟩
  · exact isValue_iff.2 (by simp)
  · intro f hf
    simp [isValue_iff.1 hf]

/-- The value of a stack is the composite of the values. -/
theorem isValue_stack {D : Diagram (boundary X) (boundary Y)}
    {D' : Diagram (boundary Y) (boundary Z)}
    {H : Diagram (boundary X) (boundary Z)} {f : obj X ⟶ obj Y} {g : obj Y ⟶ obj Z}
    (hf : IsValue r D f) (hg : IsValue r D' g) (h : D.IsStack D' H) : IsValue r H (f ≫ g) := by
  rw [isValue_iff] at *
  rw [h.presentedVal_eq r.isRibbon _ (isCentred_boundary Y), hf, hg]
  simp

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  IsCentredEvaluation.functorBraided in
open Functor.LaxMonoidal in
/-- The value of two ribbon graphs side by side is the tensor product of the values. -/
theorem isValue_tensor {D : Diagram (boundary X) (boundary Y)}
    {D' : Diagram (boundary X') (boundary Y')}
    {H : Diagram (boundary (X.tensor X')) (boundary (Y.tensor Y'))} {f : obj X ⟶ obj Y}
    {g : obj X' ⟶ obj Y'} (hf : IsValue r D f) (hg : IsValue r D' g) (h : D.IsTensor D' H) :
    IsValue r H (f ⊗ₘ g) := by
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have hev := isCentredEvaluation_presentedVal r.isRibbon
  rw [isValue_iff] at hf hg
  let A₁ : (RibbonCat.centred ℤ C).FullSubcategory := ⟨boundary X, isCentred_boundary X⟩
  let B₁ : (RibbonCat.centred ℤ C).FullSubcategory := ⟨boundary Y, isCentred_boundary Y⟩
  let A₂ : (RibbonCat.centred ℤ C).FullSubcategory := ⟨boundary X', isCentred_boundary X'⟩
  let B₂ : (RibbonCat.centred ℤ C).FullSubcategory := ⟨boundary Y', isCentred_boundary Y'⟩
  let u : A₁ ⟶ B₁ := ObjectProperty.homMk (D.toHom ℤ)
  let w : A₂ ⟶ B₂ := ObjectProperty.homMk (D'.toHom ℤ)
  have hn := μ_natural (hev.functor ℤ) u w
  have hu := (hev.evalHom_toHom ℤ _ _ D).trans hf
  have hw := (hev.evalHom_toHom ℤ _ _ D').trans hg
  have huw := (congrArg (hev.evalHom ℤ (isCentred_boundary (X.tensor X'))
    (isCentred_boundary (Y.tensor Y'))) (RibbonCat.tensorHom_toHom ℤ h)).trans
      (hev.evalHom_toHom ℤ _ _ H)
  change (hev.functor ℤ).map u = _ at hu
  change (hev.functor ℤ).map w = _ at hw
  change (hev.functor ℤ).map (u ⊗ₘ w) = _ at huw
  rw [hu, hw, huw] at hn
  refine isValue_iff.2 (eq_of_square (μ (hev.functor ℤ) A₁ A₂) (μ (hev.functor ℤ) B₁ B₂)
    (rowEval X ⊗ᵢ rowEval X') (rowEval Y ⊗ᵢ rowEval Y') _ _ _ _ (f ⊗ₘ g)
    inferInstance hn (evalObjTensor_comp_rowEval X X') (evalObjTensor_comp_rowEval Y Y') ?_)
  exact (tensorHom_comp_tensorHom _ _ _ _).symm.trans
    (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _).symm)

end Published2.RibbonValueSanity
