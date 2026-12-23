/-
Tests for the internal Hom as a module functor in its first argument.
-/
import Canon.Lemmas.Links2.InternalHom.OneObject
import Canon.Published2.InternalHom.RightLinear

/-!
# Tests for the internal Hom as a module functor in its first argument

* The structure maps are the evaluations of the duals, read through the evaluations of the internal
  Homs.
* The one-object category of a commutative group: the structure map is the scalar by which the
  object evaluates on its dual.
-/

namespace Published2.InternalHom.RightLinearSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite
  Functor.LaxRightLinear

universe v₁ u₁ v₂ u₂

attribute [local instance] DualBimodule.rightAction

/-- The structure map `Hom(m, n) ⊗ c ⟶ Hom(ᘁc ⊙ₗ m, n)`, followed by the evaluation at `ᘁc ⊙ₗ m`, is
the evaluation of `c` on its left dual followed by the evaluation at `m`. -/
theorem μᵣ_ev (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M] (m n : M)
    (c : C) :
    (rightLinear C n).toLaxRightLinear.μᵣ (op m) c ⊵ₗ ((ᘁc : C) ⊙ₗ m) ≫
        internalHomEv C ((ᘁc : C) ⊙ₗ m) n =
      (αₗ ((internalHomFunctor C m).obj n ⊗ c) (ᘁc : C) m).inv ≫
        ((α_ ((internalHomFunctor C m).obj n) c (ᘁc : C)).hom ≫
          (internalHomFunctor C m).obj n ◁ ε_ (ᘁc : C) c ≫ (ρ_ _).hom) ⊵ₗ m ≫ internalHomEv C m n :=
  actDualIso_inv_ev C (ᘁc : C) c m n

section OneObject

attribute [local instance] SingleObj.commMonoidalCategory OneObject.hasInternalHom

/-- In the one-object category of a commutative group the structure map is the scalar by which the
object evaluates on its dual. -/
theorem μᵣ_oneObject {G : Type} [CommGroup G] (g : G) :
    letI := OneObject.leftRigid g
    letI := rightLinear (SingleObj G) (SingleObj.star G)
    μᵣ ((internalHomBifunctor (SingleObj G) (SingleObj G)).flip.obj (SingleObj.star G))
      (op (SingleObj.star G)) (SingleObj.star G) = g⁻¹ := by
  let _ := OneObject.leftRigid g
  let e : G := internalHomEv (SingleObj G) (SingleObj.star G) (SingleObj.star G)
  have h : e * _ = e * (1 * g⁻¹ * 1) * 1 :=
    μᵣ_ev (SingleObj G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
  rw [one_mul, mul_one, mul_one] at h
  exact mul_left_cancel h

end OneObject

end Published2.InternalHom.RightLinearSanity
