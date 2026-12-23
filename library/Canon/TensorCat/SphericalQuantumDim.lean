/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.Pivotal

/-!
# The quantum dimension of an object

In a spherical category every endomorphism of an object has a trace, an endomorphism of the unit
object, and the quantum dimension of an object is the trace of its identity morphism.  Barrett
and Westbury take the left trace.  The left trace exists in every pivotal category, and the
definition is made there; in a spherical category the right trace gives the same value.

## Main definitions

* `CategoryTheory.PivotalCategoryB.quantumDim X`: the quantum dimension of the object `X`, an
  endomorphism of the unit object.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The quantum dimension of an object `X`: the endomorphism of the unit object that the left
trace assigns to the identity morphism of `X`.

See more: barrett-westbury-pl-invariants p.6
Convention: the source works in a spherical category; the formula is read in every pivotal category, and in a spherical category it is also the right trace of the identity, so that an object and its dual have the same quantum dimension. -/
def quantumDim (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  leftTrace (𝟙 X)

end PivotalCategoryB

end CategoryTheory
