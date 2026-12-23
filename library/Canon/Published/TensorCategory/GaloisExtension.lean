/-
Galois extensions of the unit object by commutative algebras.
-/
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Data.Finite.Defs

/-!
# Galois extensions

A finite group `G` of automorphisms of a commutative ring `S`, with the ring of invariants `R`,
makes `S` a Galois extension of `R` if the map `S ⊗ S → ∏ S`, `s ⊗ t ↦ (s σ(t))_σ`, with one factor
for every `σ` in `G`, is an isomorphism.  This makes sense for the commutative algebra objects of
every braided monoidal category.

## Main definition

* `Published.TensorCategory.IsGaloisExtension A σ`: the algebra `A` is a Galois extension of the
  unit object, with the group that acts by `σ`.
-/

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory Limits
open scoped MonObj

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The finite group `G` acts on the commutative algebra object `A` by automorphisms of algebras,
and `A` is a **Galois extension** of the unit object with this group: the unit object is the object
of invariants, and the morphism `A ⊗ A → ∏ A`, `s ⊗ t ↦ (s σ(t))_σ`, with one factor for every `σ`
in `G`, is an isomorphism, so that `A ⊗ A` is a product of copies of `A`.

See more: Rognes, Galois extensions of structured ring spectra, arXiv:math/0502183, Definition 2.3.1
(after Chase, Harrison and Rosenberg, 1965)
Convention: the classical definition has a commutative ring over its ring of invariants, an algebra object of the category of modules; here the category is any braided monoidal one. -/
structure IsGaloisExtension {G : Type w} [Group G] [Finite G] (A : C) [MonObj A] [IsCommMonObj A]
    (σ : G →* End A) : Prop where
  /-- The group acts by homomorphisms of algebras. -/
  isMonHom : ∀ g, IsMonHom (σ g : A ⟶ A)
  /-- The unit object is the object of invariants. -/
  existsUnique_invariant : ∀ {X : C} (f : X ⟶ A), (∀ g, f ≫ σ g = f) →
    ∃! k : X ⟶ 𝟙_ C, k ≫ η[A] = f
  /-- The morphisms `s ⊗ t ↦ s σ(t)` make `A ⊗ A` the product of copies of `A`. -/
  nonempty_isLimit : Nonempty (IsLimit (Fan.mk (A ⊗ A) fun g => A ◁ σ g ≫ μ[A]))

end Published.TensorCategory
