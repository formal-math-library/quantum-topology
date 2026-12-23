/-
Tests for faithful module categories.
-/
import Canon.TensorCat.FaithfulModule
import Canon.Lemmas.TensorCat.FaithfulModule

/-!
# Tests for faithful module categories

* The condition in terms of a decomposition `𝟙 ≅ ⨁ᵢ 𝟙ᵢ` of the unit object into simple objects:
  a module category is faithful exactly when no `𝟙ᵢ` acts by the zero functor; the summands of
  any such decomposition are direct summands of the unit object, and every simple direct summand
  of the unit object is isomorphic to one of them.
* Over a multitensor category with simple unit object, in particular over the
  finite-dimensional vector spaces, a module category is faithful exactly when it has a nonzero
  object.
* Examples: a multitensor category is faithful over itself; so are the finite-dimensional
  rational vector spaces.
* Non-example: the zero category, on which every object acts as the identity functor, is a
  module category that is not faithful.
* If every nonzero object acts by a nonzero functor, the module category is faithful.

The module categories used here are the regular one (`TensorCat.isModuleCategory_self`) and the
zero category with the trivial action (`TensorCat.isModuleCategory_zeroCat`).
-/

namespace TensorCat

namespace FaithfulModuleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ u

/-- The summands of a decomposition of the unit object into simple objects are simple direct
summands of the unit object, and every simple direct summand of the unit object is isomorphic
to one of them. -/
theorem summand_iff_of_iso_biproduct {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasKernels C] [MonoidalCategory C] {ι : Type} [Fintype ι] (S : ι → C) [HasBiproduct S]
    (hS : ∀ j, Simple (S j)) (e : 𝟙_ C ≅ ⨁ S) (T : C) [Simple T] :
    (∃ (i : T ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ T), i ≫ p = 𝟙 T) ↔ ∃ j, Nonempty (T ≅ S j) := by
  constructor
  · rintro ⟨i, p, hip⟩
    exact exists_iso_of_simple_summand S hS e i p hip
  · rintro ⟨j, ⟨f⟩⟩
    exact ⟨f.hom ≫ biproduct.ι S j ≫ e.inv, e.hom ≫ biproduct.π S j ≫ f.inv, by simp⟩

section General

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsMultitensor k C]

/-- Example. A multitensor category, acting on itself by the tensor product, is a faithful
module category: a simple object `S` sends the unit object to `S ⊗ 𝟙 ≅ S`, which is not
zero. -/
theorem regular : IsFaithfulModule k C C :=
  isFaithfulModule_self k C

/-- Non-example. Over a multitensor category whose unit object is simple, the zero category
with the trivial action is not faithful: the unit object acts by the zero functor. -/
theorem not_zeroCat [Simple (𝟙_ C)] : ¬ IsFaithfulModule k C ZeroCat.{v₂, u₂} :=
  not_isFaithfulModule_of_forall_isZero ZeroCat.isZero

variable (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [IsModuleCategory k C M]

/-- For a decomposition `𝟙 ≅ ⨁ᵢ 𝟙ᵢ` of the unit object into simple objects, a module category is
faithful exactly when for every `i` the functor `m ↦ 𝟙ᵢ ⊙ₗ m` is not zero. -/
theorem iff_of_iso_biproduct {ι : Type} [Fintype ι] (S : ι → C) [HasBiproduct S]
    (hS : ∀ j, Simple (S j)) (e : 𝟙_ C ≅ ⨁ S) :
    IsFaithfulModule k C M ↔ ∀ j, ∃ m : M, ¬ IsZero (S j ⊙ₗ m) :=
  isFaithfulModule_iff_of_iso_biproduct S hS e

/-- Over a multitensor category whose unit object is simple, as in a tensor category, a module
category is faithful exactly when it has a nonzero object. -/
theorem iff_exists_not_isZero [Simple (𝟙_ C)] :
    IsFaithfulModule k C M ↔ ∃ m : M, ¬ IsZero m :=
  isFaithfulModule_iff_of_simple_unit

/-- If every nonzero object of the acting category acts by a nonzero functor, the module
category is faithful. -/
theorem of_forall_not_isZero (h : ∀ X : C, ¬ IsZero X → ∃ m : M, ¬ IsZero (X ⊙ₗ m)) :
    IsFaithfulModule k C M :=
  isFaithfulModule_of_forall_not_isZero h

/-- If a simple direct summand of the unit object acts by the zero functor, the module category
is not faithful. -/
theorem not_of_forall_isZero (S : C) [Simple S] (i : S ⟶ 𝟙_ C) (p : 𝟙_ C ⟶ S)
    (hip : i ≫ p = 𝟙 S) (h : ∀ m : M, IsZero (S ⊙ₗ m)) : ¬ IsFaithfulModule k C M := fun hf => by
  obtain ⟨m, hm⟩ := hf S inferInstance ⟨i, p, hip⟩
  exact hm (h m)

end General

section Examples

/-- Example. The finite-dimensional rational vector spaces are a faithful module category over
themselves. -/
theorem fgModuleCat_rat : IsFaithfulModule ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  isFaithfulModule_self ℚ _

/-- Non-example. The zero category with the trivial action is a module category over the
finite-dimensional rational vector spaces that is not faithful. -/
theorem not_fgModuleCat_zeroCat_rat :
    ¬ IsFaithfulModule ℚ (FGModuleCat.{0} ℚ) ZeroCat.{0, 0} :=
  not_isFaithfulModule_of_forall_isZero ZeroCat.isZero

/-- Value. A module category over the finite-dimensional vector spaces is faithful exactly when
it has a nonzero object. -/
theorem fgModuleCat_iff (k : Type u) [Field k] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction (FGModuleCat.{u} k) M]
    [IsModuleCategory k (FGModuleCat.{u} k) M] :
    IsFaithfulModule k (FGModuleCat.{u} k) M ↔ ∃ m : M, ¬ IsZero m :=
  isFaithfulModule_iff_of_simple_unit

end Examples

end FaithfulModuleSanity

end TensorCat
