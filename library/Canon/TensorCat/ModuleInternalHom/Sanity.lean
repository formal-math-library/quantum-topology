/-
Tests for the internal Hom of two objects of a module category.
-/
import Canon.TensorCat.ModuleInternalHom
import Canon.Lemmas.Ostrik.InternalHom
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for the internal Hom of two objects of a module category

* The notion is `TensorCat.InternalHom`, and the calculus of that notion applies: the
  representing bijections are given by the evaluation, and two internal Homs of the same
  objects differ by a unique isomorphism compatible with the evaluations.
* A fusion category acting on itself: in the finite-dimensional rational vector spaces every
  two objects have an internal Hom, it is `Y ⊗ X*`, and its dimension is the product of the
  dimensions.  The internal Hom of the unit object and `Y` is `Y`.
* The monoidal category of a monoid, acting on itself: an internal Hom of the elements `a` and
  `b` of the group of integers is the element `b - a`, and in the monoid of natural numbers the
  elements `1` and `0` have no internal Hom.
-/

namespace TensorCat.ModuleInternalHomSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The internal Hom of two objects of a module category is the internal Hom used for the
algebras of internal endomorphisms. -/
theorem moduleInternalHom_eq (X Y : M) : ModuleInternalHom C X Y = InternalHom C X Y :=
  rfl

/-- The bijection of an internal Hom sends a morphism `f : Z ⟶ obj` to `f` acting on `X`,
followed by the morphism `obj ⊙ₗ X ⟶ Y` matched with the identity of `obj`. -/
theorem homEquiv_symm_eq {X Y : M} (h : ModuleInternalHom C X Y) {Z : C} (f : Z ⟶ h.obj) :
    (h.homEquiv Z).symm f = f ⊵ₗ X ≫ (h.homEquiv h.obj).symm (𝟙 h.obj) :=
  InternalHom.homEquiv_symm_apply h f

/-- An internal Hom is determined up to a unique isomorphism: between the objects of two
internal Homs of `X` and `Y` there is exactly one isomorphism that carries the evaluation of
the second to the evaluation of the first. -/
theorem existsUnique_iso {X Y : M} (h h' : ModuleInternalHom C X Y) :
    ∃! i : h.obj ≅ h'.obj,
      i.hom ⊵ₗ X ≫ (h'.homEquiv h'.obj).symm (𝟙 h'.obj) = (h.homEquiv h.obj).symm (𝟙 h.obj) :=
  InternalHom.existsUnique_iso_ev h h'

/-- An object isomorphic to an internal Hom of `X` and `Y` is an internal Hom of `X` and `Y`. -/
def ofIso {X Y : M} (h : ModuleInternalHom C X Y) {H : C} (i : h.obj ≅ H) :
    ModuleInternalHom C X Y where
  obj := H
  homEquiv Z := (h.homEquiv Z).trans (Iso.homToEquiv i)
  homEquiv_naturality f g := by
    simp [h.homEquiv_naturality]

/-- The object of the internal Hom carried along an isomorphism is the target of the
isomorphism. -/
theorem ofIso_obj {X Y : M} (h : ModuleInternalHom C X Y) {H : C} (i : h.obj ≅ H) :
    (ofIso h i).obj = H :=
  rfl

end General

section Regular

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A monoidal category acts on itself by its tensor product.  If `X` has a dual `X'`, then
`Y ⊗ X'` is an internal Hom of `X` and `Y`, by the bijection between the morphisms
`Z ⊗ X ⟶ Y` and `Z ⟶ Y ⊗ X'`. -/
def ofDual (X X' Y : C) [ExactPairing X X'] : ModuleInternalHom C X Y where
  obj := Y ⊗ X'
  homEquiv Z := tensorRightHomEquiv Z X X' Y
  homEquiv_naturality := fun {Z Z'} f g => by
    apply (tensorRightHomEquiv Z X X' Y).symm.injective
    rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    rfl

/-- In a monoidal category acting on itself, the object of every internal Hom of `X` and `Y`
is isomorphic to `Y ⊗ X'`, for `X'` a dual of `X`. -/
theorem nonempty_iso_tensor_dual (X X' Y : C) [ExactPairing X X'] (h : ModuleInternalHom C X Y) :
    Nonempty (h.obj ≅ Y ⊗ X') :=
  ⟨(existsUnique_iso h (ofDual X X' Y)).exists.choose⟩

/-- In a monoidal category acting on itself, the object of every internal Hom of the unit
object and `Y` is isomorphic to `Y`. -/
theorem nonempty_iso_of_unit (Y : C) (h : ModuleInternalHom C (𝟙_ C) Y) : Nonempty (h.obj ≅ Y) :=
  ⟨(existsUnique_iso h (ofDual (𝟙_ C) (𝟙_ C) Y)).exists.choose ≪≫ ρ_ Y⟩

end Regular

section Vec

/-- The finite-dimensional rational vector spaces are a fusion category, and act on themselves:
every two of them have an internal Hom. -/
theorem nonempty_fgModuleCat (X Y : FGModuleCat.{0} ℚ) :
    Nonempty (ModuleInternalHom (FGModuleCat.{0} ℚ) X Y) :=
  ⟨ofDual X (FGModuleCat.FGModuleCatDual ℚ X) Y⟩

/-- The dimension of the object of an internal Hom of two finite-dimensional vector spaces is
the product of their dimensions. -/
theorem finrank_obj_fgModuleCat (X Y : FGModuleCat.{0} ℚ)
    (h : ModuleInternalHom (FGModuleCat.{0} ℚ) X Y) :
    Module.finrank ℚ h.obj = Module.finrank ℚ X * Module.finrank ℚ Y := by
  obtain ⟨i⟩ := nonempty_iso_tensor_dual X (FGModuleCat.FGModuleCatDual ℚ X) Y h
  rw [(FGModuleCat.isoToLinearEquiv i).finrank_eq]
  have e : Module.finrank ℚ (Y ⊗ FGModuleCat.FGModuleCatDual ℚ X : FGModuleCat.{0} ℚ) =
      Module.finrank ℚ (TensorProduct ℚ Y (Module.Dual ℚ X)) := rfl
  rw [e, Module.finrank_tensorProduct, Subspace.dual_finrank_eq, Nat.mul_comm]

end Vec

section Monoid

/-- In the monoidal category of the group of integers, acting on itself, the object of an
internal Hom of the elements `a` and `b` is the element `b - a`. -/
theorem obj_eq_div (a b : Multiplicative ℤ)
    (h : ModuleInternalHom (Discrete (Multiplicative ℤ)) (Discrete.mk a) (Discrete.mk b)) :
    h.obj = Discrete.mk (b / a) := by
  have e : h.obj.as * a = b := Discrete.eq_of_hom ((h.homEquiv h.obj).symm (𝟙 h.obj))
  exact Discrete.ext (eq_div_of_mul_eq' e)

/-- In the monoidal category of the monoid of natural numbers, acting on itself, the elements
`1` and `0` have no internal Hom: no natural number `n` has `n + 1 = 0`. -/
theorem isEmpty_one_zero :
    IsEmpty (ModuleInternalHom (Discrete (Multiplicative ℕ))
      (Discrete.mk (Multiplicative.ofAdd 1)) (Discrete.mk (Multiplicative.ofAdd 0))) := by
  refine ⟨fun h => ?_⟩
  have e : h.obj.as * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 0 :=
    Discrete.eq_of_hom ((h.homEquiv h.obj).symm (𝟙 h.obj))
  have e' := congrArg Multiplicative.toAdd e
  simp at e'

end Monoid

end TensorCat.ModuleInternalHomSanity
