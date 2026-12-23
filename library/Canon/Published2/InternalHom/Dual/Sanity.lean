/-
Tests for the internal Hom out of an object acted on by an object with a dual.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Sanity
import Canon.Lemmas.Links2.InternalHom.OneObject
import Canon.Lemmas.Links2.InternalHom.Transpose
import Canon.Published2.InternalHom.Dual

/-!
# Tests for internal Homs and duals

* The isomorphism, read through the evaluations of the internal Homs, is the evaluation of the
  duality; this determines it.
* Finite-dimensional vector spaces: the dimensions.
* The one-object category of a commutative group: the isomorphism is the scalar of the evaluation,
  so that it depends on the duality.
* Sets: without duals there is no such isomorphism.
-/

namespace Published2.InternalHom.DualSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂

/-- The inverse `Hom(m, n) ⊗ y ⟶ Hom(x ⊙ₗ m, n)`, followed by the evaluation at `x ⊙ₗ m`, is the
evaluation of the duality followed by the evaluation at `m`; and no other morphism has this
property. -/
theorem existsUnique_inv_app (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction C M] [HasInternalHom C M] (x y : C) [ExactPairing x y]
    (m n : M) (f : (internalHomFunctor C m).obj n ⊗ y ⟶ (internalHomFunctor C (x ⊙ₗ m)).obj n) :
    f = ((actDualIso M x y).inv.app (op m)).app n ↔
      f ⊵ₗ (x ⊙ₗ m) ≫ internalHomEv C (x ⊙ₗ m) n =
        (αₗ ((internalHomFunctor C m).obj n ⊗ y) x m).inv ≫
          ((α_ ((internalHomFunctor C m).obj n) y x).hom ≫
            (internalHomFunctor C m).obj n ◁ ε_ x y ≫ (ρ_ _).hom) ⊵ₗ m ≫ internalHomEv C m n :=
  ⟨fun h => by rw [h]; exact actDualIso_inv_ev C x y m n,
    fun h => hom_ext C (h.trans (actDualIso_inv_ev C x y m n).symm)⟩

/-- For finite-dimensional vector spaces the isomorphism says that the dimension of
`Hom(x ⊗ m, n)` is the one of `Hom(m, n)` times the one of `x`. -/
theorem finrank_internalHom (x m n : FGModuleCat ℚ) :
    letI := vecHasInternalHom_prepWitness
    Module.finrank ℚ ((internalHomFunctor (FGModuleCat ℚ) (x ⊗ m)).obj n) =
      Module.finrank ℚ ((internalHomFunctor (FGModuleCat ℚ) m).obj n) * Module.finrank ℚ x := by
  let _ := vecHasInternalHom_prepWitness
  have e : (internalHomFunctor (FGModuleCat ℚ) (x ⊗ m)).obj n ≅
      (internalHomFunctor (FGModuleCat ℚ) m).obj n ⊗ xᘁ :=
    ((actDualIso (FGModuleCat ℚ) x xᘁ).app (op m)).app n
  refine (FGModuleCat.isoToLinearEquiv e).finrank_eq.trans ?_
  exact (Module.finrank_tensorProduct (S := ℚ)
    (M := (internalHomFunctor (FGModuleCat ℚ) m).obj n) (M' := Module.Dual ℚ x)).trans
      (by rw [Subspace.dual_finrank_eq])

/-- Without duals there is no such isomorphism: the empty set acts on sets, and the maps out of its
product with `m` are not the pairs of a map out of `m` and an element of a fixed set `y`. -/
theorem not_exists_type :
    letI := hasInternalHom_type.{0}
    ¬ ∃ y : Type, ∀ m n : Type, Nonempty ((internalHomFunctor Type (Empty ⊗ m)).obj n ≅
      (internalHomFunctor Type m).obj n ⊗ y) := by
  rintro ⟨y, h⟩
  let _ := hasInternalHom_type.{0}
  obtain ⟨i⟩ := h Unit Empty
  obtain ⟨e⟩ := nonempty_internalHomFunctor_type_equiv (Empty ⊗ Unit : Type) Empty
  obtain ⟨e'⟩ := nonempty_internalHomFunctor_type_equiv Unit Empty
  exact (e' (i.hom (e.symm fun x => x.1)).1 ()).elim

section OneObject

attribute [local instance] SingleObj.commMonoidalCategory OneObject.hasInternalHom

/-- In the one-object category of a commutative group the isomorphism is the scalar by which the
object evaluates on its dual. -/
theorem inv_app_oneObject {G : Type} [CommGroup G] (g : G) :
    letI := OneObject.selfPairing g
    ((actDualIso (SingleObj G) (SingleObj.star G) (SingleObj.star G)).inv.app
      (op (SingleObj.star G))).app (SingleObj.star G) = g⁻¹ := by
  let _ := OneObject.selfPairing g
  let e : G := internalHomEv (SingleObj G) (SingleObj.star G) (SingleObj.star G)
  have h : e * _ = e * (1 * g⁻¹ * 1) * 1 := actDualIso_inv_ev (SingleObj G) (SingleObj.star G)
    (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
  rw [one_mul, mul_one, mul_one] at h
  exact mul_left_cancel h

end OneObject

end Published2.InternalHom.DualSanity
