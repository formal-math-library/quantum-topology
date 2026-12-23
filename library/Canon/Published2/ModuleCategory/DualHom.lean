import Canon.TensorCat.InternalHom
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals and morphisms in a module category

Let a monoidal category `C` act on a category `M`, and let the objects `X` and `X'` of `C` be dual
to each other.  Then the functor `X' ⊙ₗ -` is left adjoint to `X ⊙ₗ -`.  With an internal Hom from
`m` to `n` the morphisms from `m` to `X ⊙ₗ n` become morphisms of `C` from `X'` to that internal
Hom.

## Main definitions

* `Published2.ModuleCategory.dualHomEquiv`: the bijection between the morphisms `X' ⊙ₗ m ⟶ n` and
  the morphisms `m ⟶ X ⊙ₗ n`.
* `Published2.ModuleCategory.internalHomDualEquiv`: the bijection between the morphisms
  `m ⟶ X ⊙ₗ n` and the morphisms from `X'` to an internal Hom from `m` to `n`.
-/

namespace Published2.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

private theorem pentagon_inv (a b c : C) (m : M) :
    a ⊴ₗ (αₗ b c m).hom ≫ (αₗ a b (c ⊙ₗ m)).inv =
      (αₗ a (b ⊗ c) m).inv ≫ (α_ a b c).inv ⊵ₗ m ≫ (αₗ (a ⊗ b) c m).hom := by
  rw [Iso.eq_inv_comp, ← cancel_epi ((α_ a b c).hom ⊵ₗ m), associator_actionHom_assoc]
  simp

private theorem pentagon_hom (a b c : C) (m : M) :
    (αₗ a b (c ⊙ₗ m)).hom ≫ a ⊴ₗ (αₗ b c m).inv =
      (αₗ (a ⊗ b) c m).inv ≫ (α_ a b c).hom ⊵ₗ m ≫ (αₗ a (b ⊗ c) m).hom := by
  rw [Iso.eq_inv_comp, ← cancel_mono (a ⊴ₗ (αₗ b c m).hom)]
  simp

variable (X X' : C) [ExactPairing X X']

private theorem coevaluation_evaluation_act (m : M) :
    X' ⊴ₗ (λₗ m).inv ≫ X' ⊴ₗ η_ X X' ⊵ₗ m ≫ X' ⊴ₗ (αₗ X X' m).hom ≫
      (αₗ X' X (X' ⊙ₗ m)).inv ≫ ε_ X X' ⊵ₗ (X' ⊙ₗ m) ≫ (λₗ (X' ⊙ₗ m)).hom = 𝟙 _ := by
  have h := congrArg (· ⊵ₗ m) (ExactPairing.coevaluation_evaluation X X')
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc] at h
  rw [← Iso.eq_inv_comp] at h
  rw [reassoc_of% pentagon_inv, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h, ← leftUnitor_actionHom, inv_hom_actionHomLeft, Category.comp_id,
    rightUnitor_actionHom]
  simp

private theorem evaluation_coevaluation_act (m : M) :
    (λₗ (X ⊙ₗ m)).inv ≫ η_ X X' ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X X' (X ⊙ₗ m)).hom ≫
      X ⊴ₗ (αₗ X' X m).inv ≫ X ⊴ₗ ε_ X X' ⊵ₗ m ≫ X ⊴ₗ (λₗ m).hom = 𝟙 _ := by
  have h := congrArg (· ⊵ₗ m) (ExactPairing.evaluation_coevaluation X X')
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft] at h
  simp only [← Category.assoc, Iso.comp_inv_eq] at h
  simp only [Category.assoc] at h
  rw [reassoc_of% pentagon_hom, actionHomLeft_action]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h, ← rightUnitor_actionHom, inv_hom_actionHomLeft, Category.comp_id,
    leftUnitor_actionHom]
  simp

/-- The bijection between the morphisms `X' ⊙ₗ m ⟶ n` and the morphisms `m ⟶ X ⊙ₗ n` of a category
`M` on which the monoidal category `C` acts, for dual objects `X` and `X'` of `C`: it exhibits the
functor `X' ⊙ₗ -` as a left adjoint of `X ⊙ₗ -`.

See more: egno-tensor-categories p.150
Convention: `X'` is the left dual `X*` in the sense of the source, with evaluation `X' ⊗ X ⟶ 𝟙_ C` and coevaluation `𝟙_ C ⟶ X ⊗ X'`; in Mathlib's words it is a right dual of `X`. -/
def dualHomEquiv (m n : M) : (X' ⊙ₗ m ⟶ n) ≃ (m ⟶ X ⊙ₗ n) where
  toFun f := (λₗ m).inv ≫ η_ X X' ⊵ₗ m ≫ (αₗ X X' m).hom ≫ X ⊴ₗ f
  invFun g := X' ⊴ₗ g ≫ (αₗ X' X n).inv ≫ ε_ X X' ⊵ₗ n ≫ (λₗ n).hom
  left_inv f := by
    have h : X' ⊴ₗ X ⊴ₗ f ≫ (αₗ X' X n).inv = (αₗ X' X (X' ⊙ₗ m)).inv ≫ (X' ⊗ X) ⊴ₗ f := by simp
    simp only [actionHomRight_comp, Category.assoc]
    rw [reassoc_of% h, action_exchange_assoc, unit_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (reassoc_of% coevaluation_evaluation_act X X' m) f
  right_inv g := by
    have h : (αₗ X X' m).hom ≫ X ⊴ₗ X' ⊴ₗ g = (X ⊗ X') ⊴ₗ g ≫ (αₗ X X' (X ⊙ₗ n)).hom := by simp
    simp only [actionHomRight_comp]
    rw [reassoc_of% h, ← action_exchange_assoc, unit_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, evaluation_coevaluation_act, Category.comp_id]

/-- The bijection between the morphisms `m ⟶ X ⊙ₗ n` of a category `M` on which the monoidal
category `C` acts and the morphisms `X' ⟶ H` of `C`, for dual objects `X` and `X'` of `C` and an
internal Hom `H` from `m` to `n`.  Both sides are in bijection with the morphisms `X' ⊙ₗ m ⟶ n`.

See more: egno-tensor-categories p.165
Convention: `X'` is the left dual `X*` in the sense of the source, with evaluation `X' ⊗ X ⟶ 𝟙_ C`; in Mathlib's words `X` is a left dual of `X'`. -/
def internalHomDualEquiv {m n : M} (H : InternalHom C m n) : (m ⟶ X ⊙ₗ n) ≃ (X' ⟶ H.obj) :=
  (dualHomEquiv X X' m n).symm.trans (H.homEquiv X')

end Published2.ModuleCategory
