/-
Values of pants on which the associator is that of the category up to scalars.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.AlphaValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.UnitColour

/-!
# Removing the scalars of the associator

When the associator acts on the values of two pants as that of the category up to the quotient
`γ l / γ i` of scalars of the outer legs, the pentagon makes `γ` multiplicative, and the values
divided by `γ y`, for the outgoing colour `y`, have the associator of the category.

## Main results

* `PieceSystem.exists_unscaledValues`: **values with the associator of the category.**
-/

universe w v v' u' u

open CategoryTheory MonoidalCategory
open CategoryTheory.Bicategory (BinarySentence RibbonGen₁)
open Bicategory.RibbonGen₁ (A one a)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.PieceSystem

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {I : Type u} (z : I → C) {S : PieceSystem.{v'} I k CylinderCell.{u}}
  (hW : IsSimpleFamily k fun i => (HasRightDual.rightDual (z i) : C)) (o : I)
  (ι : 𝟙_ C ≅ (HasRightDual.rightDual (z o) : C))
  (Φ : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k]
    (𝟙_ C ⟶ z y ⊗ ((HasRightDual.rightDual (z i) : C) ⊗ (HasRightDual.rightDual (z j) : C))))

include hW ι in
/-- **Values with the associator of the category**, from values whose associator has scalars. -/
theorem exists_unscaledValues (hS : S.IsSpanned) (hS' : S.IsCoherent)
    (hS₀ : ∀ {b c : FreeMonoidalCategory PUnit.{u + 1}}
      (x : Bicategory.BinaryWord₁.Symbol PUnit.{u + 1} b c) (X : WordColour I b), S.symVec x X ≠ 0)
    (hpent : ∀ X Y v, S.act pentagonLeft X Y v = S.act pentagonRight X Y v) {γ : I → k}
    (hγ : ∀ i, γ i ≠ 0) :
    let W : I → C := fun i => HasRightDual.rightDual (z i)
    (∃ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a)
        ((i, j), l) y →ₗ[k] (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
      (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x) (w : S.space RibbonGen₁.m (i, x) y),
        R i j l y (S.rightTree v w) =
          Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) ∧
      ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x) (w : S.space RibbonGen₁.m (x, l) y),
        R i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
          (γ l / γ i) • (Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
            (α_ (W i) (W j) (W l)).hom))) →
    ∃ Φ' : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k] (𝟙_ C ⟶ z y ⊗ (W i ⊗ W j)),
      (∀ i j y v, γ y • Φ' i j y v = Φ i j y v) ∧
      ∀ R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((one A).tensor RibbonGen₁.m)).comp a)
          ((i, j), l) y →ₗ[k] (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))),
        (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x)
            (w : S.space RibbonGen₁.m (i, x) y),
          R i j l y (S.rightTree v w) =
            Φ' i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ' j l x v))) →
        ∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x)
            (w : S.space RibbonGen₁.m (x, l) y),
          R i j l y (S.act assocCell ((i, j), l) y (S.leftTree v w)) =
            Φ' x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ' i j x v) ▷ W l ≫
              (α_ (W i) (W j) (W l)).hom) := by
  rintro W ⟨R, hR, hRα⟩
  let Φ' : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k] (𝟙_ C ⟶ z y ⊗ (W i ⊗ W j)) :=
    fun i j y => Φ i j y ≪≫ₗ LinearEquiv.smulOfNeZero k _ (γ y)⁻¹ (inv_ne_zero (hγ y))
  have hΦ' : ∀ i j y v, Φ' i j y v = (γ y)⁻¹ • Φ i j y v := fun _ _ _ _ => rfl
  refine ⟨Φ', fun i j y v => by rw [hΦ', smul_inv_smul₀ (hγ y)], ?_⟩
  refine alpha_of_exists_rightTreeValues z (fun i j y => (Φ' i j y).toLinearMap) hS
    ⟨fun i j l y => (γ y * (γ j * γ l / γ o))⁻¹ • R i j l y, fun i j l x y v w => ?_,
      fun i j l x y v w => ?_⟩
  · refine (congrArg ((γ y * (γ j * γ l / γ o))⁻¹ • ·) (hR i j l x y v w)).trans ?_
    by_cases hv : v = 0
    · simp [hv]
    have h := mul_eq_mul_of_ne_zero z hW o ι Φ hR hRα hS hS' hS₀ hpent hγ hv
    simp only [LinearEquiv.coe_coe, hΦ', map_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, Linear.smul_comp, smul_smul]
    rw [h, mul_div_cancel_left₀ _ (hγ o), mul_inv_rev]
  · refine (congrArg ((γ y * (γ j * γ l / γ o))⁻¹ • ·) (hRα i j l x y v w)).trans ?_
    by_cases hv : v = 0
    · simp [hv]
    have h := mul_eq_mul_of_ne_zero z hW o ι Φ hR hRα hS hS' hS₀ hpent hγ hv
    simp only [LinearEquiv.coe_coe, hΦ', map_smul, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul]
    refine congrArg (· • _) ?_
    have := hγ i
    have := hγ j
    have := hγ l
    have := hγ o
    have := hγ x
    have := hγ y
    field_simp
    rw [← h, mul_comm]

end ShortProofs.TuraevViroExtended.Pieces.PieceSystem

end
