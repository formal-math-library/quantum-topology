/-
Tests for the balancing of the internal Hom of a bimodule category.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom.Sanity
import Canon.Lemmas.Links2.InternalHom.OneObject
import Canon.Lemmas.Links2.InternalHom.Transpose
import Canon.Published2.InternalHom.Balancing

/-!
# Tests for the balancing of the internal Hom

* The isomorphism, read through the evaluations of the internal Homs, is the evaluation of the
  duality; this determines it.
* Finite-dimensional vector spaces: the dimensions.
* The one-object category of a commutative group: the isomorphism is the scalar of the evaluation,
  so that it depends on the duality.
-/

namespace Published2.InternalHom.BalancingSanity

open CategoryTheory MonoidalCategory MonoidalCategory.MonoidalLeftAction Opposite

open scoped MonoidalRightAction

universe v u

/-- The isomorphism `Hom(m, n ⊙ᵣ y) ⟶ Hom(m ⊙ᵣ x, n)`, followed by the evaluation at `m ⊙ᵣ x`, is
the evaluation at `m` followed by the evaluation of the duality; and no other morphism has this
property. -/
theorem existsUnique_hom_app (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [TensorCat.BimoduleCategory C D M] [HasInternalHom C M] (x y : D) [ExactPairing x y] (m n : M)
    (f : (internalHomFunctor C m).obj (n ⊙ᵣ y) ⟶ (internalHomFunctor C (m ⊙ᵣ x)).obj n) :
    f = ((balancing C M x y).hom.app (op m)).app n ↔
      f ⊵ₗ (m ⊙ᵣ x) ≫ internalHomEv C (m ⊙ᵣ x) n =
        (TensorCat.BimoduleCategory.middleAssocIso _ m x).inv ≫
          (internalHomEv C m (n ⊙ᵣ y)) ⊵ᵣ x ≫ (αᵣ n y x).inv ≫ n ⊴ᵣ ε_ x y ≫ (ρᵣ n).hom :=
  ⟨fun h => by rw [h]; exact balancing_hom_ev C x y m n,
    fun h => hom_ext C (h.trans (balancing_hom_ev C x y m n).symm)⟩

/-- For finite-dimensional vector spaces the isomorphism says that `Hom(m ⊗ x, n)` and
`Hom(m, n ⊗ xᘁ)` have the same dimension. -/
theorem finrank_internalHom (x m n : FGModuleCat ℚ) :
    letI := vecHasInternalHom_prepWitness
    Module.finrank ℚ ((internalHomFunctor (FGModuleCat ℚ) m).obj (n ⊗ xᘁ)) =
      Module.finrank ℚ ((internalHomFunctor (FGModuleCat ℚ) (m ⊗ x)).obj n) := by
  let _ := vecHasInternalHom_prepWitness
  exact (FGModuleCat.isoToLinearEquiv
    (((balancing (FGModuleCat ℚ) (FGModuleCat ℚ) x xᘁ).app (op m)).app n)).finrank_eq

section OneObject

attribute [local instance] SingleObj.commMonoidalCategory OneObject.hasInternalHom

/-- In the one-object category of a commutative group the isomorphism is the scalar by which the
object evaluates on its dual. -/
theorem hom_app_oneObject {G : Type} [CommGroup G] (g : G) :
    letI := OneObject.selfPairing g
    ((balancing (SingleObj G) (SingleObj G) (SingleObj.star G) (SingleObj.star G)).hom.app
      (op (SingleObj.star G))).app (SingleObj.star G) = g⁻¹ := by
  let _ := OneObject.selfPairing g
  let e : G := internalHomEv (SingleObj G) (SingleObj.star G) (SingleObj.star G)
  have h : e * _ = 1 * g⁻¹ * 1 * e * 1 := balancing_hom_ev (SingleObj G)
    (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
  rw [one_mul, mul_one, mul_one, mul_comm (g⁻¹)] at h
  exact mul_left_cancel h

end OneObject

end Published2.InternalHom.BalancingSanity
