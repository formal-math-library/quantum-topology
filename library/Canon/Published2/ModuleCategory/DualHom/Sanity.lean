import Canon.Published2.ModuleCategory.DualHom
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for duals and morphisms in a module category

* Both bijections are natural in all objects.
* For a monoidal category acting on itself the first bijection is that of Mathlib, and the second
  one takes the coevaluation to the identity.
* For vector spaces the second bijection takes a vector to its evaluation.
-/

namespace Published2.ModuleCategory.DualHomSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

section Naturality

variable {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {m m' n n' : M}

section

variable (X X' : C) [ExactPairing X X']

theorem dualHomEquiv_comp (f : X' ⊙ₗ m ⟶ n) (g : n ⟶ n') :
    dualHomEquiv X X' m n' (f ≫ g) = dualHomEquiv X X' m n f ≫ X ⊴ₗ g := by
  simp [dualHomEquiv]

theorem dualHomEquiv_act_comp (h : m' ⟶ m) (f : X' ⊙ₗ m ⟶ n) :
    dualHomEquiv X X' m' n (X' ⊴ₗ h ≫ f) = h ≫ dualHomEquiv X X' m n f := by
  rw [← Equiv.eq_symm_apply]
  conv_lhs => rw [← (dualHomEquiv X X' m n).symm_apply_apply f]
  simp [dualHomEquiv]

end

theorem dualHomEquiv_mate_comp {X Y : C} [HasRightDual X] [HasRightDual Y] (p : X ⟶ Y)
    (f : (Xᘁ : C) ⊙ₗ m ⟶ n) :
    dualHomEquiv Y Yᘁ m n ((pᘁ) ⊵ₗ m ≫ f) = dualHomEquiv X Xᘁ m n f ≫ p ⊵ₗ n := by
  have h := congrArg (· ⊵ₗ m) (coevaluation_comp_rightAdjointMate p)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft] at h
  simp only [← Category.assoc, Iso.cancel_iso_inv_right] at h
  simp only [Category.assoc] at h
  simp only [dualHomEquiv, Equiv.coe_fn_mk, actionHomRight_comp, Category.assoc, reassoc_of% h,
    action_exchange]

variable (X X' : C) [ExactPairing X X']

/-- The morphism `X' ⟶ Hom(m, n)` of `g : m ⟶ X ⊙ₗ n` is the one from which `g` is recovered by the
coevaluation of `X` and the evaluation of the internal Hom. -/
theorem internalHomDualEquiv_eq_iff (H : InternalHom C m n) (g : m ⟶ X ⊙ₗ n) (u : X' ⟶ H.obj) :
    internalHomDualEquiv X X' H g = u ↔ (λₗ m).inv ≫ η_ X X' ⊵ₗ m ≫ (αₗ X X' m).hom ≫
      X ⊴ₗ (u ⊵ₗ m ≫ (H.homEquiv H.obj).symm (𝟙 H.obj)) = g := by
  have h : u ⊵ₗ m ≫ (H.homEquiv H.obj).symm (𝟙 H.obj) = (H.homEquiv X').symm u := by
    rw [Equiv.eq_symm_apply, H.homEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  rw [h]
  exact (Equiv.eq_symm_apply _).symm.trans eq_comm

theorem mate_comp_internalHomDualEquiv {X Y : C} [HasRightDual X] [HasRightDual Y] (p : X ⟶ Y)
    (H : InternalHom C m n) (g : m ⟶ X ⊙ₗ n) :
    internalHomDualEquiv Y Yᘁ H (g ≫ p ⊵ₗ n) = pᘁ ≫ internalHomDualEquiv X Xᘁ H g := by
  obtain ⟨f, rfl⟩ := (dualHomEquiv X Xᘁ m n).surjective g
  simp [internalHomDualEquiv, ← dualHomEquiv_mate_comp, H.homEquiv_naturality]

theorem internalHomDualEquiv_comp_act (H : InternalHom C m n) (H' : InternalHom C m n')
    (g : m ⟶ X ⊙ₗ n) (h : n ⟶ n') : internalHomDualEquiv X X' H' (g ≫ X ⊴ₗ h) =
      internalHomDualEquiv X X' H g ≫
        H'.homEquiv H.obj ((H.homEquiv H.obj).symm (𝟙 H.obj) ≫ h) := by
  obtain ⟨f, rfl⟩ := (dualHomEquiv X X' m n).surjective g
  rw [← H'.homEquiv_naturality, ← dualHomEquiv_comp]
  have h : H.homEquiv X' f ⊵ₗ m ≫ (H.homEquiv H.obj).symm (𝟙 H.obj) = f := by
    rw [← (H.homEquiv X').apply_eq_iff_eq, H.homEquiv_naturality, Equiv.apply_symm_apply,
      Category.comp_id]
  simp [internalHomDualEquiv, reassoc_of% h]

theorem internalHomDualEquiv_comp (H : InternalHom C m n) (H' : InternalHom C m' n)
    (h : m' ⟶ m) (g : m ⟶ X ⊙ₗ n) : internalHomDualEquiv X X' H' (h ≫ g) =
      internalHomDualEquiv X X' H g ≫
        H'.homEquiv H.obj (H.obj ⊴ₗ h ≫ (H.homEquiv H.obj).symm (𝟙 H.obj)) := by
  obtain ⟨f, rfl⟩ := (dualHomEquiv X X' m n).surjective g
  rw [← H'.homEquiv_naturality, ← dualHomEquiv_act_comp, ← action_exchange_assoc]
  have h : H.homEquiv X' f ⊵ₗ m ≫ (H.homEquiv H.obj).symm (𝟙 H.obj) = f := by
    rw [← (H.homEquiv X').apply_eq_iff_eq, H.homEquiv_naturality, Equiv.apply_symm_apply,
      Category.comp_id]
  simp [internalHomDualEquiv, h]

end Naturality

/-- For the action of a monoidal category on itself the bijection is that of Mathlib. -/
theorem dualHomEquiv_self (X X' m n : C) [ExactPairing X X'] :
    dualHomEquiv X X' m n = tensorLeftHomEquiv m X X' n := rfl

/-- In a monoidal category acting on itself an object `n` is an internal Hom from the unit to
`n`. -/
def unitHom (n : C) : InternalHom C (𝟙_ C) n where
  obj := n
  homEquiv Z := (ρ_ Z).homFromEquiv
  homEquiv_naturality f g := by simp

/-- The coevaluation `𝟙_ C ⟶ X ⊗ X'` corresponds to the identity of `X'`. -/
theorem internalHomDualEquiv_coevaluation (X X' : C) [ExactPairing X X'] :
    internalHomDualEquiv X X' (unitHom X') (η_ X X') = 𝟙 X' := by
  change (ρ_ X').inv ≫ X' ◁ η_ X X' ≫ (α_ X' X X').inv ≫ ε_ X X' ▷ X' ≫ (λ_ X').hom = 𝟙 X'
  simp

open scoped TensorProduct in
/-- A vector `v` of a finite-dimensional vector space `V`, as the linear map from the scalars to
`V ⊗ K` with value `v ⊗ 1` at `1`, corresponds to the evaluation at `v` on the dual space. -/
theorem internalHomDualEquiv_vector {K : Type} [Field K] (V : FGModuleCat K) (v : V)
    (g : 𝟙_ (FGModuleCat K) ⟶ V ⊗ 𝟙_ (FGModuleCat K)) (hg : g.hom (1 : K) = v ⊗ₜ[K] (1 : K))
    (φ : Module.Dual K V) :
    (internalHomDualEquiv V (FGModuleCat.FGModuleCatDual K V) (unitHom _) g).hom φ = φ v := by
  change (λ_ (𝟙_ (FGModuleCat K))).hom.hom ((ε_ V (FGModuleCat.FGModuleCatDual K V) ▷ _).hom
    ((α_ (FGModuleCat.FGModuleCatDual K V) V _).inv.hom (φ ⊗ₜ g.hom (1 : K)))) = _
  rw [hg]
  exact mul_one (φ v)

end Published2.ModuleCategory.DualHomSanity
