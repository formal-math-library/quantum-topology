import Canon.Published2.RelativeTensor
import Canon.TensorCat.RightModule.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Tests for balanced morphisms

The balanced morphisms out of `M ⊗ N` are those that factor through `M ⊗_A N`, in one way. Out of
`A ⊗ N` they are those that factor through the action on `N`. For modules over a ring the condition
is `f (m a ⊗ n) = f (m ⊗ n a)`; the map `z ⊗ w ↦ re z im w` on the complex numbers fails it.
-/

namespace Published2.RelativeTensorTests

open CategoryTheory MonoidalCategory Limits MonObj RelativeTensor TensorCat TensorCat.RightMod

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A : C} [MonObj A] [IsCommMonObj A]

/-- The balanced morphisms are those that factor through the tensor product over `A`, and they do so
in one way only. -/
theorem isBalanced_iff_existsUnique [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (M N : RightMod A) {Z : C} (f : M.X ⊗ N.X ⟶ Z) :
    IsBalanced M N f ↔ ∃! g : (M ⊗ N).X ⟶ Z, tensorπ M N ≫ g = f := by
  constructor
  · intro h
    have h' := tensorπ_desc f h
    exact ⟨tensorDesc f h, h', fun g hg => (cancel_epi (tensorπ M N)).1 (hg.trans h'.symm)⟩
  · rintro ⟨g, rfl, -⟩
    have h := congrArg (· ≫ g) (tensorπ_condition M N)
    simpa only [IsBalanced, Category.assoc] using h

/-- The balanced morphisms out of `A ⊗ N` are those that factor through the action of `A` on `N`. -/
theorem isBalanced_unit_iff (N : RightMod A) {Z : C} (f : A ⊗ N.X ⟶ Z) :
    IsBalanced (RightMod.unit A) N f ↔ ∃ g, ((β_ A N.X).hom ≫ N.act) ≫ g = f := by
  constructor
  · intro h
    refine ⟨(λ_ N.X).inv ≫ η[A] ▷ N.X ≫ f, ?_⟩
    have h' : μ[A] ▷ N.X ≫ f = (α_ A A N.X).hom ≫ A ◁ ((β_ A N.X).hom ≫ N.act) ≫ f := h
    have h1 := congrArg ((η[A] ▷ A) ▷ N.X ≫ ·) h'
    simp only [← comp_whiskerRight_assoc, MonObj.one_mul] at h1
    rw [← cancel_epi ((λ_ A).hom ▷ N.X), h1, associator_naturality_left_assoc,
      ← whisker_exchange_assoc]
    simp
  · rintro ⟨g, rfl⟩
    have h := congrArg (· ≫ g) (lact_mul N)
    simp only [Category.assoc] at h
    rw [Category.assoc]
    exact h

end General

/-- For modules over an algebra `A` over a commutative ring the condition reads
`f (m a ⊗ n) = f (m ⊗ n a)`. -/
theorem isBalanced_moduleCat_iff {k : Type u} [CommRing k] {A : ModuleCat.{u} k} [MonObj A]
    (M N : RightMod A) {Z : ModuleCat.{u} k} (f : M.X ⊗ N.X ⟶ Z) :
    IsBalanced M N f ↔ ∀ (m : M.X) (a : A) (n : N.X),
      f.hom (M.act.hom (m ⊗ₜ a) ⊗ₜ n) = f.hom (m ⊗ₜ N.act.hom (n ⊗ₜ a)) := by
  constructor
  · intro h m a n
    exact congrArg (fun g => g.hom ((m ⊗ₜ a) ⊗ₜ n)) h
  · intro h
    exact ModuleCat.MonoidalCategory.tensor_ext₃' h

section Complex

/-- The complex numbers as an algebra in the category of real vector spaces. -/
noncomputable local instance : MonObj (ModuleCat.of ℝ ℂ) :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℝ ℂ)

/-- The product `z ⊗ w ↦ z w` of complex numbers is balanced over the complex numbers. -/
theorem isBalanced_mul :
    IsBalanced (RightMod.unit (ModuleCat.of ℝ ℂ)) (RightMod.unit (ModuleCat.of ℝ ℂ))
      (ModuleCat.ofHom (LinearMap.mul' ℝ ℂ)) :=
  (isBalanced_moduleCat_iff _ _ _).2 fun (m a n : ℂ) => by
    change m * a * n = m * (n * a)
    ring

/-- The real map `z ⊗ w ↦ re z im w` is not balanced over the complex numbers. -/
theorem not_isBalanced_re_im :
    ¬ IsBalanced (RightMod.unit (ModuleCat.of ℝ ℂ)) (RightMod.unit (ModuleCat.of ℝ ℂ))
      (ModuleCat.ofHom (LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map Complex.reLm Complex.imLm)) := by
  intro h
  have h := (isBalanced_moduleCat_iff _ _ _).1 h (1 : ℂ) Complex.I (1 : ℂ)
  change (1 * Complex.I).re * (1 : ℂ).im = (1 : ℂ).re * (1 * Complex.I).im at h
  simp at h

end Complex

end Published2.RelativeTensorTests
