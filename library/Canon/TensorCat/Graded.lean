/-
Gradings of tensor categories by groups.
-/
import Canon.TensorCat.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.Algebra.Group.Basic

/-!
# Gradings of tensor categories by groups

* `TensorCat.Grading G C`: a grading of the monoidal preadditive category `C` by the
  group `G`, that is a decomposition of `C` into a direct sum of full subcategories `C_g`,
  `g ∈ G`, each closed under finite direct sums, kernels and cokernels, with
  `C_g ⊗ C_h ⊆ C_{gh}` and the unit object in `C_1`.
* `TensorCat.Grading.IsFaithful`: every `C_g` has a non-zero object.

The component of degree `1` of a grading is a monoidal subcategory
(`ObjectProperty.IsMonoidal`), so that Mathlib makes the full subcategory on it a
`k`-linear monoidal category when `C` is one.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ u₁

/-- A grading of a monoidal preadditive category `C` by a group `G`: a decomposition of `C`
into the direct sum of full subcategories `component g`, `g : G` (the objects that are
homogeneous of degree `g`), each of them an abelian subcategory, such that the tensor
product of objects of degrees `g` and `h` has degree `g * h`. The unit object has degree
`1`, so that the component of degree `1` is a tensor subcategory.

That `C` is the direct sum of the components means: every object is a direct sum of
finitely many homogeneous objects, and there is no non-zero morphism between homogeneous
objects of different degrees. That a component is an abelian subcategory means: it is
closed under isomorphisms, finite direct sums, kernels and cokernels. The tensor product
of `C` is additive in each variable, as in a tensor category.

Convention: `C` is any preadditive monoidal category whose tensor product is additive in each variable, not only a tensor category; direct sums are finite biproducts, given by bilimit bicones, the empty one making each component contain the zero objects, and the kernels and cokernels are those that exist in `C`.

See more: egno-tensor-categories p.100; egno-tensor-categories p.101 -/
structure Grading (G : Type w) [Group G] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [MonoidalCategory C] where
  /-- The objects that are homogeneous of degree `g`. -/
  component : G → ObjectProperty C
  /-- The tensor product of objects of degrees `g` and `h` has degree `g * h`. -/
  tensor_mem : ∀ {g h : G} {X Y : C}, component g X → component h Y →
    component (g * h) (X ⊗ Y)
  /-- There is no non-zero morphism between homogeneous objects of different degrees. -/
  eq_zero_of_ne : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, component g X → component h Y →
    ∀ f : X ⟶ Y, f = 0
  /-- The unit object is homogeneous of degree `1`. -/
  unit_mem : component 1 (𝟙_ C)
  /-- Every object is a direct sum of finitely many homogeneous objects. -/
  exists_decomposition : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
    (∀ i, component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)
  /-- Each component is closed under finite direct sums: the point of a bilimit bicone on
  finitely many objects of degree `g` has degree `g`. -/
  biproduct_mem : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
    (∀ i, component g (Y i)) → component g b.pt
  /-- Each component is closed under isomorphisms. -/
  isClosedUnderIsomorphisms : ∀ g : G, (component g).IsClosedUnderIsomorphisms
  /-- Each component is closed under kernels: a kernel of a morphism between objects of
  degree `g` has degree `g`. -/
  isClosedUnderKernels : ∀ g : G, (component g).IsClosedUnderKernels
  /-- Each component is closed under cokernels: a cokernel of a morphism between objects of
  degree `g` has degree `g`. -/
  isClosedUnderCokernels : ∀ g : G, (component g).IsClosedUnderCokernels
  /-- The tensor product of `C` is additive in each variable. -/
  monoidalPreadditive : MonoidalPreadditive C

namespace Grading

variable {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [MonoidalCategory C]

/-- The component of degree `1` of a grading contains the unit object and is closed under
tensor products. -/
instance isMonoidal_component_one (γ : Grading G C) : (γ.component 1).IsMonoidal where
  prop_unit := γ.unit_mem
  prop_tensor X Y hX hY := by
    have h := γ.tensor_mem hX hY
    rwa [mul_one] at h

/-- A grading is faithful when every component contains a non-zero object.

See more: egno-tensor-categories p.101 -/
def IsFaithful (γ : Grading G C) : Prop :=
  ∀ g : G, ∃ X : C, γ.component g X ∧ ¬ IsZero X

end Grading

end TensorCat
