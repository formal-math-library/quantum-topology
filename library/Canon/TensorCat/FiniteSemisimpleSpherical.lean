/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.SemisimpleSpherical

/-!
# Finite semisimple spherical categories, by a finite list of simple objects

A semisimple spherical category in the sense of Barrett and Westbury is finite when it has only
finitely many simple objects up to isomorphism.  This file states the condition without
isomorphism classes: some finite set of objects contains an isomorphic copy of every simple
object.

## Main definitions

* `CategoryTheory.IsFiniteSemisimpleSphericalCategory k C`: the category `C` is a semisimple
  spherical category over `k` with finitely many simple objects up to isomorphism.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A finite semisimple spherical category over the field `k`: a semisimple spherical category
that has only finitely many simple objects up to isomorphism.  The last condition is stated with
a finite list: there is a finite set of objects of the category such that every simple object is
isomorphic to a member of the set.  Simple objects are those whose endomorphisms are the
scalars.

See more: barrett-westbury-pl-invariants p.8 -/
def IsFiniteSemisimpleSphericalCategory : Prop :=
  IsSemisimpleSpherical k C ∧
    ∃ s : Finset C, ∀ X : C, IsSimpleObject k X → ∃ Y ∈ s, Nonempty (X ≅ Y)

end CategoryTheory
