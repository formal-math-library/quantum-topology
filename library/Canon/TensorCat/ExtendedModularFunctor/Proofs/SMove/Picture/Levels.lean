/-
The values of the levels of the picture of the S-move and of their stack.
-/
import Canon.Lemmas.RibbonGraph.Eval.Monoidal
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.RowJoin
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Middle
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# The levels of the picture

The picture is a stack of five slabs.  The lowest and the highest hold the coupons, the next ones
a cup and a cap between upright ribbons, the middle one the two crossings.  Values are compared
through `LatticeConjectures.Skein.LabelledLanes.rowComparison`.

## Main results

* `BordismPresentation.ModularFunctor.presentedVal_tensor`: the value of a juxtaposition.
* `BordismPresentation.ModularFunctor.presentedVal_cupSlab`, `presentedVal_capSlab`: the slabs
  of the cup and of the cap.
* `BordismPresentation.ModularFunctor.exists_stack_levels`: the stack of the five slabs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set TensorCat
open LatticeConjectures.Skein.LabelledLanes (rowComparison)

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Rows

variable {A : Boundary C} {R R' : FreeMonoidalCategory (C × Bool)}

/-- Rows with the same signed colours are compared through their rebracketing. -/
theorem rowComparison_comp_rowMap (e : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (e' : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R') (s : R ⟶ R') :
    (rowComparison A R e).hom ≫ RibbonDiagramB.rowMap s = (rowComparison A R' e').hom := by
  rw [rowComparison, rowComparison, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    RibbonDiagramB.rowIso_hom_comp_rowMap s]
  simp

/-- A conjugate by the comparisons with some rows is one by those with rebracketed rows. -/
theorem rowComparison_conj {B : Boundary C} {S S' : FreeMonoidalCategory (C × Bool)}
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (eA' : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R')
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S)
    (eB' : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S') (s : R ⟶ R') (t : S' ⟶ S)
    {m : RibbonDiagramB.obj R' ⟶ RibbonDiagramB.obj S'}
    {n : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj S}
    (h : RibbonDiagramB.rowMap s ≫ m ≫ RibbonDiagramB.rowMap t = n) :
    (rowComparison A R' eA').hom ≫ m ≫ (rowComparison B S' eB').inv =
      (rowComparison A R eA).hom ≫ n ≫ (rowComparison B S eB).inv := by
  have hB : (rowComparison B S' eB').inv =
      RibbonDiagramB.rowMap t ≫ (rowComparison B S eB).inv := by
    rw [Iso.eq_comp_inv, ← rowComparison_comp_rowMap eB' eB t, Iso.inv_hom_id_assoc]
  rw [← rowComparison_comp_rowMap eA eA' s, ← h, hB]
  simp only [Category.assoc]

/-- The points of a juxtaposition show the juxtaposed rows. -/
theorem map_ptObj_tensor {B : Boundary C} {S : FreeMonoidalCategory (C × Bool)}
    (e : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (e' : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S) :
    (A.tensor B).pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (R.tensor S) := by
  rw [Boundary.map_ptObj_pointList_tensor, e, e']
  rfl

/-- The empty boundary shows the empty row. -/
theorem map_ptObj_empty : (Boundary.empty : Boundary C).pointList.map Boundary.ptObj =
    RibbonDiagramB.endObjs (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) := by
  rw [Boundary.pointList_empty]
  rfl

end Rows

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The value of a juxtaposition is the tensor product of the values.** -/
theorem presentedVal_tensor {A B A' B' : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred) {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) :
    H.presentedVal hθ (hA.tensor hA') (hB.tensor hB') = (Boundary.evalObjTensor A A').inv ≫
      (F.presentedVal hθ hA hB ⊗ₘ G.presentedVal hθ hA' hB') ≫
        (Boundary.evalObjTensor B B').hom := by
  have : MonoidalLinear ℤ C :=
    ⟨fun X _ _ r f => map_zsmul ((tensorLeft X).mapAddHom) r f,
      fun r _ _ f Y => map_zsmul ((tensorRight Y).mapAddHom) r f⟩
  have hev := isCentredEvaluation_presentedVal hθ
  have key : hev.evalHom ℤ (hA.tensor hA') (hB.tensor hB') (H.toHom ℤ) =
      hev.evalHom ℤ (hA.tensor hA') (hB.tensor hA')
          (RibbonCat.tensorHom ℤ (F.toHom ℤ) (RibbonCat.idHom ℤ A')) ≫
        hev.evalHom ℤ (hB.tensor hA') (hB.tensor hB')
          (RibbonCat.tensorHom ℤ (RibbonCat.idHom ℤ B) (G.toHom ℤ)) := by
    rw [← hev.evalHom_stackHom, RibbonCat.stackHom_tensorHom, RibbonCat.stackHom_idHom_right,
      RibbonCat.stackHom_idHom_left, RibbonCat.tensorHom_toHom ℤ hT]
  rw [IsCentredEvaluation.evalHom_toHom, hev.evalHom_tensorHom_idHom_left ℤ hB hA' hB'
    (hB.tensor hA') (hB.tensor hB'), IsCentredEvaluation.evalHom_toHom] at key
  have hl := hev.evalObjTensor_natural_left ℤ hA hB hA' (hA.tensor hA') (hB.tensor hA')
    (F.toHom ℤ)
  rw [IsCentredEvaluation.evalHom_toHom] at hl
  rw [← Iso.inv_comp_eq] at hl
  rw [key, ← hl]
  simp [MonoidalCategory.tensorHom_def]

/-- The value of a juxtaposition, between juxtaposed rows. -/
theorem presentedVal_tensor_rows {A B A' B' : Boundary C}
    {R S R' S' : FreeMonoidalCategory (C × Bool)} (hA : A.IsCentred) (hB : B.IsCentred)
    (hA' : A'.IsCentred) (hB' : B'.IsCentred)
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S)
    (eA' : A'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R')
    (eB' : B'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S')
    {F : Diagram A B} {G : Diagram A' B'} {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj S}
    {g : RibbonDiagramB.obj R' ⟶ RibbonDiagramB.obj S'}
    (hF : F.presentedVal hθ hA hB = (rowComparison A R eA).hom ≫ f ≫ (rowComparison B S eB).inv)
    (hG : G.presentedVal hθ hA' hB' =
      (rowComparison A' R' eA').hom ≫ g ≫ (rowComparison B' S' eB').inv)
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) :
    H.presentedVal hθ (hA.tensor hA') (hB.tensor hB') =
      (rowComparison _ _ (map_ptObj_tensor eA eA')).hom ≫ (f ⊗ₘ g) ≫
        (rowComparison _ _ (map_ptObj_tensor eB eB')).inv := by
  have key : ∀ {a a' b b' r r' : C} (S : a ≅ b) (T : a' ≅ b') (c : b ≅ r) (c' : b' ≅ r')
      (e : a ≅ r) (e' : a' ≅ r') (m : r ⟶ r'), S.hom ≫ c.hom = e.hom → T.hom ≫ c'.hom = e'.hom →
      S.inv ≫ (e.hom ≫ m ≫ e'.inv) ≫ T.hom = c.hom ≫ m ≫ c'.inv := by
    intro a a' b b' r r' S T c c' e e' m h h'
    obtain rfl : S ≪≫ c = e := Iso.ext h
    obtain rfl : T ≪≫ c' = e' := Iso.ext h'
    simp
  rw [presentedVal_tensor hθ hA hB hA' hB' hT, hF, hG, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom]
  exact key _ _ _ _ (rowComparison A R eA ⊗ᵢ rowComparison A' R' eA')
    (rowComparison B S eB ⊗ᵢ rowComparison B' S' eB') _
    (LatticeConjectures.Skein.LabelledLanes.evalObjTensor_comp_rowComparison eA eA' _)
    (LatticeConjectures.Skein.LabelledLanes.evalObjTensor_comp_rowComparison eB eB' _)

/-- **Ribbons without crossings change nothing.** -/
theorem presentedVal_upright {A B : Boundary C} {R : FreeMonoidalCategory (C × Bool)}
    (hA : A.IsCentred) (hB : B.IsCentred)
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R) (D : Diagram A B)
    (hc : D.graph.coupons = 0)
    (hD : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).1 = 1 / 2 ∧ 0 < (D.framing r s).1 ∧
      (deriv (D.strand r) s).2.2 ≠ 0) :
    D.presentedVal hθ hA hB =
      (rowComparison A R eA).hom ≫ 𝟙 _ ≫ (rowComparison B R eB).inv := by
  rw [(isCentredEvaluation_presentedVal hθ).monotone hA hB D (eA.trans eB.symm) hc hD]
  simp [rowComparison]

/-- A value known as an arrow is conjugate to it by the comparisons with the rows. -/
theorem presentedVal_eq_of_arrow {A B : Boundary C} {R S : FreeMonoidalCategory (C × Bool)}
    (hA : A.IsCentred) (hB : B.IsCentred)
    (eA : A.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs R)
    (eB : B.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs S) {D : Diagram A B}
    {f : RibbonDiagramB.obj R ⟶ RibbonDiagramB.obj S}
    (h : Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk
      ((RibbonDiagramB.rowIso R).hom ≫ f ≫ (RibbonDiagramB.rowIso S).inv)) :
    D.presentedVal hθ hA hB = (rowComparison A R eA).hom ≫ f ≫ (rowComparison B S eB).inv := by
  obtain ⟨h₁, h₂, h₃⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  rw [h₃]
  simp [rowComparison]

/-- The bracketed row of three entries directed upwards, followed by the empty row. -/
abbrev tripleRow (V X X' : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (V, true)).tensor ((FreeMonoidalCategory.of (X, true)).tensor
    ((FreeMonoidalCategory.of (X', true)).tensor .unit))

section Slabs

open LatticeConjectures.Skein

variable {V X X' Y Y' : C} {P P' Q Q' M : Boundary C} (hP : P.IsCentred) (hP' : P'.IsCentred)
  (hQ : Q.IsCentred) (hQ' : Q'.IsCentred) (hM : M.IsCentred)
  {F : Diagram P P'} {G : Diagram Q Q'} (hFc : F.graph.coupons = 0)
  (hF : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (F.strand r s).1 = 1 / 2 ∧ 0 < (F.framing r s).1 ∧
    (deriv (F.strand r) s).2.2 ≠ 0)
  (hGc : G.graph.coupons = 0)
  (hG : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (G.strand r s).1 = 1 / 2 ∧ 0 < (G.framing r s).1 ∧
    (deriv (G.strand r) s).2.2 ≠ 0)

include hP hP' hQ hQ' hM hFc hF hGc hG

/-- **The slab of the cup.**  Upright ribbons `V`, `X` on the left, `X'` on the right and between
them a piece of the value of the cup of `Y` with the coupon `g`. -/
theorem presentedVal_cupSlab {g : Yᘁ ⟶ Y'}
    (eP : P.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (V, true)).tensor (.of (X, true))))
    (eP' : P'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (V, true)).tensor (.of (X, true))))
    (eQ : Q.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (.of (X', true)))
    (eQ' : Q'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (.of (X', true)))
    (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true))))
    {K : Diagram Boundary.empty M}
    (hK : K.presentedVal hθ Boundary.isCentred_empty hM =
      (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ (η_ Y Yᘁ ≫ Y ◁ g) ≫
        (rowComparison M _ eM).inv)
    {J : Diagram (Boundary.empty.tensor Q) (M.tensor Q')} (hJ : K.IsTensor G J)
    {H : Diagram (P.tensor (Boundary.empty.tensor Q)) (P'.tensor (M.tensor Q'))}
    (hH : F.IsTensor J H)
    (hA : (P.tensor (Boundary.empty.tensor Q)).IsCentred)
    (hB : (P'.tensor (M.tensor Q')).IsCentred)
    (eA : (P.tensor (Boundary.empty.tensor Q)).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (tripleRow V X X'))
    (eB : (P'.tensor (M.tensor Q')).pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle)) :
    H.presentedVal hθ hA hB = (rowComparison _ _ eA).hom ≫ cupLevel V X X' g ≫
      (rowComparison _ _ eB).inv := by
  have vJ := presentedVal_tensor_rows hθ Boundary.isCentred_empty hM hQ hQ' map_ptObj_empty eM
    eQ eQ' hK (presentedVal_upright hθ hQ hQ' eQ eQ' G hGc hG) hJ
  have vH := presentedVal_tensor_rows hθ hP hP' (Boundary.isCentred_empty.tensor hQ)
    (hM.tensor hQ') eP eP' (map_ptObj_tensor map_ptObj_empty eQ) (map_ptObj_tensor eM eQ')
    (presentedVal_upright hθ hP hP' eP eP' F hFc hF) vJ hH
  let v : FreeMonoidalCategory (C × Bool) := .of (V, true)
  let x : FreeMonoidalCategory (C × Bool) := .of (X, true)
  let x' : FreeMonoidalCategory (C × Bool) := .of (X', true)
  let s : tripleRow V X X' ⟶ (v ⊗ x) ⊗ (𝟙_ _ ⊗ x') :=
    v ◁ x ◁ ((ρ_ x').hom ≫ (λ_ x').inv) ≫ (α_ v x (𝟙_ _ ⊗ x')).inv
  let t : (v ⊗ x) ⊗ ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true)) ⊗ x') ⟶
      LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle :=
    (α_ v x ((FreeMonoidalCategory.of (Y, true)).tensor (.of (Y', true)) ⊗ x')).hom
  refine vH.trans (rowComparison_conj eA _ eB _ s t ?_)
  change (V ◁ X ◁ ((ρ_ X').hom ≫ (λ_ X').inv) ≫ (α_ V X (𝟙_ C ⊗ X')).inv) ≫
    (𝟙 (V ⊗ X) ⊗ₘ ((η_ Y Yᘁ ≫ Y ◁ g) ⊗ₘ 𝟙 X')) ≫ (α_ V X ((Y ⊗ Y') ⊗ X')).hom = _
  rw [cupLevel]
  monoidal

/-- **The slab of the cap.**  Upright ribbons `V`, `Y` on the left, `Y'` on the right and between
them a piece of the value of the cap of `X` with the coupon `f`. -/
theorem presentedVal_capSlab {f : X' ⟶ Xᘁ}
    (eP : P.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (V, true)).tensor (.of (Y, true))))
    (eP' : P'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (V, true)).tensor (.of (Y, true))))
    (eQ : Q.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (.of (Y', true)))
    (eQ' : Q'.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (.of (Y', true)))
    (eM : M.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true))))
    {K : Diagram M Boundary.empty}
    (hK : K.presentedVal hθ hM Boundary.isCentred_empty =
      (rowComparison M _ eM).hom ≫ (X ◁ f ≫ rightEval θ X) ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv)
    {J : Diagram (M.tensor Q) (Boundary.empty.tensor Q')} (hJ : K.IsTensor G J)
    {H : Diagram (P.tensor (M.tensor Q)) (P'.tensor (Boundary.empty.tensor Q'))}
    (hH : F.IsTensor J H)
    (hA : (P.tensor (M.tensor Q)).IsCentred)
    (hB : (P'.tensor (Boundary.empty.tensor Q')).IsCentred)
    (eA : (P.tensor (M.tensor Q)).pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle))
    (eB : (P'.tensor (Boundary.empty.tensor Q')).pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (tripleRow V Y Y')) :
    H.presentedVal hθ hA hB = (rowComparison _ _ eA).hom ≫ capLevel θ V Y Y' f ≫
      (rowComparison _ _ eB).inv := by
  have vJ := presentedVal_tensor_rows hθ hM Boundary.isCentred_empty hQ hQ' eM map_ptObj_empty
    eQ eQ' hK (presentedVal_upright hθ hQ hQ' eQ eQ' G hGc hG) hJ
  have vH := presentedVal_tensor_rows hθ hP hP' (hM.tensor hQ)
    (Boundary.isCentred_empty.tensor hQ') eP eP' (map_ptObj_tensor eM eQ)
    (map_ptObj_tensor map_ptObj_empty eQ')
    (presentedVal_upright hθ hP hP' eP eP' F hFc hF) vJ hH
  let v : FreeMonoidalCategory (C × Bool) := .of (V, true)
  let y : FreeMonoidalCategory (C × Bool) := .of (Y, true)
  let y' : FreeMonoidalCategory (C × Bool) := .of (Y', true)
  let s : LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle ⟶
      (v ⊗ y) ⊗ ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true)) ⊗ y') :=
    (α_ v y ((FreeMonoidalCategory.of (X, true)).tensor (.of (X', true)) ⊗ y')).inv
  let t : (v ⊗ y) ⊗ (𝟙_ _ ⊗ y') ⟶ tripleRow V Y Y' :=
    (α_ v y (𝟙_ _ ⊗ y')).hom ≫ v ◁ y ◁ ((λ_ y').hom ≫ (ρ_ y').inv)
  refine vH.trans (rowComparison_conj eA _ eB _ s t ?_)
  change (α_ V Y ((X ⊗ X') ⊗ Y')).inv ≫
    (𝟙 (V ⊗ Y) ⊗ₘ ((X ◁ f ≫ rightEval θ X) ⊗ₘ 𝟙 Y')) ≫ (α_ V Y (𝟙_ C ⊗ Y')).hom ≫
      V ◁ Y ◁ ((λ_ Y').hom ≫ (ρ_ Y').inv) = _
  dsimp only [capLevel]
  monoidal

end Slabs

/-- **The stack of the five slabs** gives the loop between the coupons. -/
theorem exists_stack_levels {V X X' Y Y' : C}
    {u : 𝟙_ C ⟶ V ⊗ X ⊗ X' ⊗ 𝟙_ C} {φ : V ⊗ Y ⊗ Y' ⊗ 𝟙_ C ⟶ 𝟙_ C} {f : X' ⟶ Xᘁ} {g : Yᘁ ⟶ Y'}
    {B₁ B₂ B₃ B₄ : Boundary C} (h₁ : B₁.IsCentred) (h₂ : B₂.IsCentred) (h₃ : B₃.IsCentred)
    (h₄ : B₄.IsCentred)
    (e₁ : B₁.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V X X'))
    (e₂ : B₂.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LatticeConjectures.Skein.LabelledLanes.labelRow (middlePoint V X Y Y' X') lowMiddle))
    (e₃ : B₃.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs
      (LatticeConjectures.Skein.LabelledLanes.labelRow (middlePoint V X Y Y' X') highMiddle))
    (e₄ : B₄.pointList.map Boundary.ptObj = RibbonDiagramB.endObjs (tripleRow V Y Y'))
    (S₀ : Diagram Boundary.empty B₁) (S₁ : Diagram B₁ B₂) (S₂ : Diagram B₂ B₃)
    (S₃ : Diagram B₃ B₄) (S₄ : Diagram B₄ Boundary.empty)
    (v₀ : S₀.presentedVal hθ Boundary.isCentred_empty h₁ =
      (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫ u ≫ (rowComparison _ _ e₁).inv)
    (v₁ : S₁.presentedVal hθ h₁ h₂ =
      (rowComparison _ _ e₁).hom ≫ cupLevel V X X' g ≫ (rowComparison _ _ e₂).inv)
    (v₂ : S₂.presentedVal hθ h₂ h₃ =
      (rowComparison _ _ e₂).hom ≫ crossingLevel V X X' Y Y' ≫ (rowComparison _ _ e₃).inv)
    (v₃ : S₃.presentedVal hθ h₃ h₄ =
      (rowComparison _ _ e₃).hom ≫ capLevel θ V Y Y' f ≫ (rowComparison _ _ e₄).inv)
    (v₄ : S₄.presentedVal hθ h₄ Boundary.isCentred_empty =
      (rowComparison _ _ e₄).hom ≫ φ ≫
        (rowComparison Boundary.empty .unit map_ptObj_empty).inv) :
    ∃ G : Diagram Boundary.empty Boundary.empty,
      G.figure = S₀.figure.map (heightMap (cutHeight 0)) ⊔
          S₁.figure.map (heightMap (cutHeight 1)) ⊔ S₂.figure.map (heightMap (cutHeight 2)) ⊔
          S₃.figure.map (heightMap (cutHeight 3)) ⊔ S₄.figure.map (heightMap (cutHeight 4)) ∧
      G.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty =
        (rowComparison Boundary.empty .unit map_ptObj_empty).hom ≫
          (u ≫ V ◁ X ◁ (f ▷ 𝟙_ C) ≫ loopWord θ V X Y ≫ V ◁ Y ◁ (g ▷ 𝟙_ C) ≫ φ) ≫
          (rowComparison Boundary.empty .unit map_ptObj_empty).inv := by
  obtain ⟨G, hfig, hval⟩ := exists_stack_five hθ S₀ S₁ S₂ S₃ S₄ Boundary.isCentred_empty h₁ h₂
    h₃ h₄ Boundary.isCentred_empty
  refine ⟨G, hfig, hval.trans ?_⟩
  have key : ∀ {E A B D F o a b c d : C} (i : E ≅ o) (j₁ : A ≅ a) (j₂ : B ≅ b) (j₃ : D ≅ c)
      (j₄ : F ≅ d) (p : o ⟶ a) (q : a ⟶ b) (r : b ⟶ c) (s : c ⟶ d) (w : d ⟶ o),
      (i.hom ≫ p ≫ j₁.inv) ≫ (j₁.hom ≫ q ≫ j₂.inv) ≫ (j₂.hom ≫ r ≫ j₃.inv) ≫
        (j₃.hom ≫ s ≫ j₄.inv) ≫ (j₄.hom ≫ w ≫ i.inv) =
      i.hom ≫ (p ≫ q ≫ r ≫ s ≫ w) ≫ i.inv := by
    intros
    simp
  rw [v₀, v₁, v₂, v₃, v₄]
  refine (key _ _ _ _ _ _ _ _ _ _).trans (congrArg (fun m => _ ≫ m ≫ _) ?_)
  exact congrArg (u ≫ ·) ((levels_eq_loopWord_assoc θ V f g φ).trans
    (congrArg (V ◁ X ◁ (f ▷ 𝟙_ C) ≫ ·) (Category.assoc _ _ _)))

end BordismPresentation.ModularFunctor

end
