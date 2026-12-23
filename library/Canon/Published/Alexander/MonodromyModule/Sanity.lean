import Canon.Published.Alexander.MonodromyModule
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the monodromy module

The classes of the elements of the group, on which the variable acts through the automorphism, the
universal property of the module, and a cyclic group.
-/

namespace Published.Alexander.MonodromyModuleSanity

open LaurentPolynomial

variable {N : Type*} [Group N] (θ : Multiplicative ℤ →* MulAut N)

/-- The class in the monodromy module of an element of the group. -/
def cls (x : N) : monodromyModule θ := Additive.ofMul (Abelianization.of x)

/-- The class of a product is the sum of the classes. -/
theorem cls_mul (x y : N) : cls θ (x * y) = cls θ x + cls θ y := rfl

/-- The monodromy module consists of the classes of the elements of the group. -/
theorem cls_surjective : Function.Surjective (cls θ) := fun x => by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (show Additive (Abelianization N) from x))
  exact ⟨k, rfl⟩

/-- Two elements have the same class exactly when they agree up to commutators. -/
theorem cls_eq_cls_iff (x y : N) : cls θ x = cls θ y ↔ x⁻¹ * y ∈ commutator N :=
  QuotientGroup.eq (s := commutator N)

/-- The variable `T` sends the class of `x` to the class of its image under the monodromy. -/
theorem T_smul_cls (n : ℤ) (x : N) :
    (T n : ℤ[T;T⁻¹]) • cls θ x = cls θ (θ (Multiplicative.ofAdd n) x) :=
  monodromyModule_T_smul θ n _

/-- **Universal property.** A homomorphism `f` from `N` to a module over the Laurent polynomials,
for which the variable acts as the automorphism, extends uniquely to a linear map on the monodromy
module. -/
theorem existsUnique_linearMap {A : Type*} [AddCommGroup A] [Module ℤ[T;T⁻¹] A]
    (f : N →* Multiplicative A)
    (hf : ∀ (n : ℤ) (x : N),
      (f (θ (Multiplicative.ofAdd n) x)).toAdd = (T n : ℤ[T;T⁻¹]) • (f x).toAdd) :
    ∃! g : monodromyModule θ →ₗ[ℤ[T;T⁻¹]] A, ∀ x, g (cls θ x) = (f x).toAdd := by
  let g : monodromyModule θ →+ A :=
    show Additive (Abelianization N) →+ A from MonoidHom.toAdditiveLeft (Abelianization.lift f)
  have hg : ∀ x, g (cls θ x) = (f x).toAdd := fun _ => rfl
  have hT : ∀ (n : ℤ) x, g ((T n : ℤ[T;T⁻¹]) • x) = (T n : ℤ[T;T⁻¹]) • g x := by
    intro n x
    obtain ⟨x, rfl⟩ := cls_surjective θ x
    rw [T_smul_cls, hg, hg, hf]
  refine ⟨{ g with map_smul' := fun p x => ?_ }, hg, fun g' hg' => LinearMap.ext fun x => ?_⟩
  · change g (p • x) = p • g x
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
    | C_mul_T n a =>
      have hC : (C a : ℤ[T;T⁻¹]) = a := eq_intCast C a
      rw [mul_smul, mul_smul, hC, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul, hT]
  · obtain ⟨x, rfl⟩ := cls_surjective θ x
    exact hg' x

/-- The automorphism `x ↦ 2 * x` of the cyclic group of order five. -/
def doubling : MulAut (Multiplicative (ZMod 5)) where
  toFun x := x ^ 2
  invFun x := x ^ 3
  left_inv x := by revert x; decide
  right_inv x := by revert x; decide
  map_mul' x y := mul_pow x y 2

/-- For the automorphism `x ↦ 2 * x` of the cyclic group of order five the variable `T` acts as the
multiplication by `2`. -/
theorem T_smul_doubling (x : monodromyModule (zpowersHom _ doubling)) :
    (T 1 : ℤ[T;T⁻¹]) • x = (2 : ℤ) • x := by
  obtain ⟨x, rfl⟩ := cls_surjective _ x
  rw [T_smul_cls, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  change cls _ (x ^ 2) = _
  rw [pow_two, cls_mul, two_zsmul]

end Published.Alexander.MonodromyModuleSanity
