import Canon.Lemmas.TensorCat.ExactModuleGenerator
import Canon.Published.ModuleCategory.Generator
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Maps

/-!
# Tests for generators of a module category

Properties: an object that yields a generator is a generator, and a generator generates the module
category in the sense of Etingof and Ostrik. In an exact module category that is not a direct sum
every object other than zero is a generator.

Examples: the unit object of a monoidal category acting on itself, and every vector space other than
zero for the category of vector spaces. Non-example: the group `ℤ/2` does not generate the category
of abelian groups.
-/

namespace Published.ModuleCategory.GeneratorSanity

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction TensorProduct

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M]

/-- An object generates if a generator is a quotient of one of the objects `X ⊙ₗ l`, when the
objects of `C` act by functors that preserve epimorphisms, as right exact functors do. -/
theorem isGenerator_of_epi {l m : M} (hm : IsGenerator C m) {X : C} (p : X ⊙ₗ l ⟶ m) [Epi p]
    (h : ∀ (X : C) ⦃a b : M⦄ (f : a ⟶ b), Epi f → Epi (X ⊴ₗ f)) : IsGenerator C l := by
  intro n
  obtain ⟨Y, q, hq⟩ := hm n
  have := h Y p inferInstance
  exact ⟨Y ⊗ X, (αₗ Y X l).hom ≫ Y ⊴ₗ p ≫ q, inferInstance⟩

/-- If `m` generates the module category, then every object `n` other than zero receives a nonzero
morphism from some `X ⊙ₗ m`. This is what Etingof and Ostrik ask of a generator. -/
theorem exists_ne_zero [HasZeroMorphisms M] {m : M} (h : IsGenerator C m) {n : M}
    (hn : ¬ IsZero n) : ∃ (X : C) (f : X ⊙ₗ m ⟶ n), f ≠ 0 := by
  obtain ⟨X, p, hp⟩ := h n
  refine ⟨X, p, ?_⟩
  rintro rfl
  exact hn (IsZero.of_epi_eq_zero (0 : X ⊙ₗ m ⟶ n) rfl)

end General

/-- **Exact module categories.** Let `M` be an exact module category over a multitensor category `C`
with enough projectives, such that every endomorphism of the identity functor of `M` that commutes
with the action is a scalar. Then every object other than zero generates `M`. -/
theorem isGenerator_of_isExactModuleCategory (k : Type*) [Field k] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [TensorCat.IsMultitensor k C]
    [EnoughProjectives C] {M : Type*} [Category* M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [TensorCat.IsExactModuleCategory k C M] {m : M} (hm : ¬ IsZero m)
    (h : ∀ ν : 𝟭 M ⟶ 𝟭 M, (∀ (c : C) (n : M), c ⊴ₗ ν.app n = ν.app (c ⊙ₗ n)) →
      ∃ a : k, ∀ n : M, ν.app n = a • 𝟙 n) : IsGenerator C m :=
  TensorCat.isActionQuotient_of_forall_smul k m hm h

section Regular

/-- In a monoidal category acting on itself the unit object generates. -/
theorem isGenerator_unit {C : Type*} [Category* C] [MonoidalCategory C] : IsGenerator C (𝟙_ C) :=
  fun n => ⟨n, (ρ_ n).hom, inferInstance⟩

universe u

/-- A module that generates the category of modules over a ring is faithful. -/
theorem annihilator_eq_bot {R : Type u} [CommRing R] {m : ModuleCat.{u} R}
    (h : IsGenerator (ModuleCat.{u} R) m) : Module.annihilator R m = ⊥ := by
  obtain ⟨X, p, hp⟩ := h (ModuleCat.of R R)
  refine (Submodule.eq_bot_iff _).2 fun r hr => ?_
  rw [Module.mem_annihilator] at hr
  have h0 (t : TensorProduct R X m) : r • t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => exact smul_zero r
    | tmul x z => rw [← TensorProduct.tmul_smul, hr, TensorProduct.tmul_zero]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective p).1 hp (1 : R)
  have h1 : r • p.hom t = 0 :=
    (map_smul p.hom r t).symm.trans ((congrArg _ (h0 t)).trans (map_zero _))
  exact (mul_one r).symm.trans ((congrArg (r • ·) ht).symm.trans h1)

/-- The group `ℤ/2` does not generate the category of abelian groups. -/
theorem not_isGenerator_zmod : ¬ IsGenerator (ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ZMod 2)) := by
  intro h
  have h2 : (2 : ℤ) ∈ Module.annihilator ℤ (ZMod 2) := by
    rw [Module.mem_annihilator]
    decide
  have h3 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := annihilator_eq_bot h ▸ h2
  simp at h3

/-- A vector space generates the category of vector spaces exactly when it is not zero. -/
theorem isGenerator_vectorSpace_iff {k : Type u} [Field k] {m : ModuleCat.{u} k} :
    IsGenerator (ModuleCat.{u} k) m ↔ Nontrivial m := by
  constructor
  · intro h
    rw [← not_subsingleton_iff_nontrivial]
    intro hm
    have h1 : (1 : k) ∈ Module.annihilator k m :=
      Module.mem_annihilator.2 fun _ => Subsingleton.elim _ _
    rw [annihilator_eq_bot h] at h1
    exact one_ne_zero ((Submodule.mem_bot k).1 h1)
  · intro hm n
    obtain ⟨v, hv⟩ := exists_ne (0 : m)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
    refine ⟨n, ModuleCat.ofHom (TensorProduct.lift ((LinearMap.lsmul k n).flip.compl₂ f)), ?_⟩
    refine (ModuleCat.epi_iff_surjective _).2 fun y => ⟨y ⊗ₜ[k] v, ?_⟩
    change f v • y = y
    rw [hf, one_smul]

end Regular

end Published.ModuleCategory.GeneratorSanity
