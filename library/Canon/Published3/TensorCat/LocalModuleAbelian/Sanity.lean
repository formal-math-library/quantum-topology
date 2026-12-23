/-
Tests for the abelian category of local modules.
-/
import Canon.Lemmas.TensorCat.Pointed
import Canon.Published3.TensorCat.LocalModuleAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Tests for `Published3.localModAbelian`

* The additive structure is the given one, and the forgetful functor is exact: kernels, cokernels
  and finite direct sums are those of the underlying objects.
* The local modules over the unit algebra are the objects of the category itself.
* The modules over an algebra of modules over a commutative ring are an example.
* The pointed braided category of a bicharacter has no direct sums; the local modules over its unit
  algebra do not form an abelian category.
-/

namespace Published3.LocalModuleAbelianSanity

universe v u

open CategoryTheory Limits MonoidalCategory TensorCat

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Abelian C]
  [MonoidalPreadditive C] (A : C) [MonObj A] [PreservesFiniteColimits (tensorRight A)]

/-- The abelian groups of morphisms are the given ones. -/
theorem toPreadditive_eq : (localModAbelian A).toPreadditive = LocalMod.preadditive :=
  rfl

/-- The forgetful functor is left exact. -/
theorem preservesFiniteLimits_forget : PreservesFiniteLimits (LocalMod.forget A) := by
  let := localModAbelian A
  have (M N : LocalMod A) (f : M ⟶ N) := Published3.LocalMod.preservesKernel_forget f
  exact Functor.preservesFiniteLimits_of_preservesKernels _

/-- The forgetful functor is right exact. -/
theorem preservesFiniteColimits_forget : PreservesFiniteColimits (LocalMod.forget A) := by
  let := localModAbelian A
  have (M N : LocalMod A) (f : M ⟶ N) := Published3.LocalMod.preservesCokernel_forget f
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

end

section Unit

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Every object is a local module over the unit algebra in one way, so that the local modules over
the unit algebra form the category itself. -/
theorem isEquivalence_forget_unit : (LocalMod.forget (𝟙_ C)).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext h⟩
  full := ⟨fun {M N} f => ⟨⟨f, by
    have hM : M.act = (ρ_ M.X).hom := by simpa using M.act_one
    have hN : N.act = (ρ_ N.X).hom := by simpa using N.act_one
    rw [hM, hN]
    exact (rightUnitor_naturality (X := M.X) (Y := N.X) f).symm⟩, rfl⟩⟩
  essSurj := ⟨fun X => ⟨⟨X, (ρ_ X).hom, by simp, by simp; monoidal, by simp⟩, ⟨Iso.refl _⟩⟩⟩

end Unit

section Modules

variable {R : Type u} [CommRing R]

/-- Tensor products of modules over a commutative ring are right exact. -/
theorem preservesFiniteColimits_tensorRight (A : ModuleCat.{u} R) :
    PreservesFiniteColimits (tensorRight A) :=
  have : PreservesFiniteColimits (tensorLeft A) := inferInstance
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight A)

/-- The modules over an algebra over a commutative ring form an abelian category. -/
theorem nonempty_abelian_moduleCat (A : ModuleCat.{u} R) [MonObj A] :
    Nonempty (Abelian (LocalMod A)) :=
  have := preservesFiniteColimits_tensorRight A
  ⟨localModAbelian A⟩

end Modules

/-- Without direct sums in the ambient category the local modules do not form an abelian category.
In the pointed category of a bicharacter not even the unit algebra has a zero module. -/
theorem isEmpty_abelian_pointed {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R]
    [Nontrivial R] (b : Bicharacter G R) : IsEmpty (Abelian (LocalMod (𝟙_ (Pointed b)))) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨Z, hZ⟩ := (inferInstance : HasZeroObject (LocalMod (𝟙_ (Pointed b))))
  have h := congrArg (fun f => Pointed.scalar f.1)
    (hZ.eq_of_src (𝟙 Z) ⟨Pointed.ofScalar 0 rfl, Pointed.hom_ext (by simp)⟩)
  exact one_ne_zero h

end Published3.LocalModuleAbelianSanity
