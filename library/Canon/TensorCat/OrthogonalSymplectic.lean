/-
Orthogonal and symplectic self-dual simple objects of an additive spherical category.
-/
import Canon.TensorCat.SemisimpleSpherical

/-!
# Orthogonal and symplectic self-dual simple objects

Let `a` be a simple object of an additive spherical category that is isomorphic to its dual
`aᘁ`.  A morphism `φ : a ⟶ aᘁ` has a transpose `φ̂ : a ⟶ aᘁ`, and transposing twice gives `φ`
back.  Since the morphisms `a ⟶ aᘁ` form a line over the ground field, an isomorphism
`φ : a ≅ aᘁ` satisfies `φ̂ = φ` or `φ̂ = -φ`, and which of the two does not depend on `φ`; the
object `a` is called orthogonal in the first case and symplectic in the second (Barrett and
Westbury).

## Main definitions

* `CategoryTheory.PivotalCategoryB.dualTranspose φ`: the transpose `φ̂` of `φ : a ⟶ aᘁ`.
* `CategoryTheory.IsOrthogonalObject k a`, `CategoryTheory.IsSymplecticObject k a`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The transpose `φ̂ : a ⟶ aᘁ` of a morphism `φ : a ⟶ aᘁ` from an object of a pivotal category
to its dual: the dual morphism `φᘁ : aᘁᘁ ⟶ aᘁ` preceded by the pivotal isomorphism
`a ≅ aᘁᘁ`. -/
def dualTranspose {a : C} (φ : a ⟶ (aᘁ : C)) : a ⟶ (aᘁ : C) :=
  (pivotalIso a).hom ≫ φᘁ

end PivotalCategoryB

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- An object `a` of an additive spherical category over the field `k` is orthogonal when it is
simple (its endomorphisms are the scalars) and there is an isomorphism `φ : a ≅ aᘁ` to its dual
that is equal to its transpose: `φ̂ = φ`.

See more: barrett-westbury-pl-invariants p.23
See more: barrett-westbury-pl-invariants p.23
Convention: duals are Mathlib's right duals and the strict involutive duality of the source is relaxed to a pivotal structure, so that the source's `φ̂` is the dual morphism `φᘁ : aᘁᘁ ⟶ aᘁ` preceded by the pivotal isomorphism `a ≅ aᘁᘁ`; the ground field `F = End(e)` is the parameter `k` of `IsAdditiveSpherical`. -/
def IsOrthogonalObject [IsAdditiveSpherical k C] (a : C) : Prop :=
  IsSimpleObject k a ∧
    ∃ φ : a ≅ (aᘁ : C), PivotalCategoryB.dualTranspose φ.hom = φ.hom

/-- An object `a` of an additive spherical category over the field `k` is symplectic when it is
simple (its endomorphisms are the scalars) and there is an isomorphism `φ : a ≅ aᘁ` to its dual
that is the opposite of its transpose: `φ̂ = -φ`.

See more: barrett-westbury-pl-invariants p.23
See more: barrett-westbury-pl-invariants p.23
Convention: duals are Mathlib's right duals and the strict involutive duality of the source is relaxed to a pivotal structure, so that the source's `φ̂` is the dual morphism `φᘁ : aᘁᘁ ⟶ aᘁ` preceded by the pivotal isomorphism `a ≅ aᘁᘁ`; the ground field `F = End(e)` is the parameter `k` of `IsAdditiveSpherical`. -/
def IsSymplecticObject [IsAdditiveSpherical k C] (a : C) : Prop :=
  IsSimpleObject k a ∧
    ∃ φ : a ≅ (aᘁ : C), PivotalCategoryB.dualTranspose φ.hom = -φ.hom

end CategoryTheory
