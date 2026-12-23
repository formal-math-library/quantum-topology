/-
Strict monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Strict monoidal categories

A monoidal category is strict when its associativity and unit isomorphisms are equalities:
the tensor product of objects is associative and unital on the nose, and the three families
of isomorphisms consist of identity morphisms.

`TensorCat.IsStrictMonoidal C` says this of a monoidal category `C`.  An isomorphism between
equal objects is an identity when it is the morphism `eqToHom` of the equality.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A monoidal category `C` with tensor product `⊗`, unit object `1`, associativity
isomorphisms `(A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)` and unit isomorphisms `A ⊗ 1 ≅ A` and `1 ⊗ A ≅ A`
is strict when each of these isomorphisms is an equality: for all objects `A`, `B`, `D` one
has `(A ⊗ B) ⊗ D = A ⊗ (B ⊗ D)`, `A ⊗ 1 = A` and `1 ⊗ A = A`, and each of the isomorphisms
is the identity morphism.

Convention: an isomorphism between equal objects is the identity when it is `eqToHom` of the equality; the unit isomorphisms are taken from `A ⊗ 1` and `1 ⊗ A` to `A`, and their inverses are identities as well.

See more: kitaev-anyons p.100
See more: egno-tensor-categories p.53
See more: kitaev-anyons p.100 -/
class IsStrictMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop where
  /-- The tensor product of objects is associative. -/
  tensor_assoc (A B D : C) : (A ⊗ B) ⊗ D = A ⊗ (B ⊗ D)
  /-- The unit object is a right unit for the tensor product of objects. -/
  tensor_unit (A : C) : A ⊗ 𝟙_ C = A
  /-- The unit object is a left unit for the tensor product of objects. -/
  unit_tensor (A : C) : 𝟙_ C ⊗ A = A
  /-- The associativity isomorphisms are identities. -/
  associator_eq (A B D : C) : (α_ A B D).hom = eqToHom (tensor_assoc A B D)
  /-- The right unit isomorphisms are identities. -/
  unitor_tensor_unit_eq (A : C) : (ρ_ A).hom = eqToHom (tensor_unit A)
  /-- The left unit isomorphisms are identities. -/
  unitor_unit_tensor_eq (A : C) : (λ_ A).hom = eqToHom (unit_tensor A)

end TensorCat
