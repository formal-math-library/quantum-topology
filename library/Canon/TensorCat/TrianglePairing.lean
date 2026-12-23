/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.TensorCat.Pivotal

/-!
# The canonical pairing of triangle state spaces

In the state sum of Barrett and Westbury the state space of a triangle with labels `a`, `b`, `c`
is the space `V(a, b, c)` of morphisms `b̂ ⟶ a ⊗ c`, where `x̂` is the dual of `x`.  A morphism
`f : b̂ ⟶ a ⊗ c` of `V(a, b, c)` and a morphism `g : b ⟶ ĉ ⊗ â` of `V(ĉ, b̂, â)` have a canonical
pairing `⟨f, g⟩`, the left trace of `f` composed with the dual morphism `ĝ : a ⊗ c ⟶ b̂` of `g`:
`CategoryTheory.PivotalCategoryB.trianglePairing f g`.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The canonical pairing `⟨f, g⟩` of the triangle state spaces `V(a, b, c)` and `V(ĉ, b̂, â)` of
a pivotal category: for `f : b̂ ⟶ a ⊗ c` and `g : b ⟶ ĉ ⊗ â` it is the left trace of the
endomorphism `a ⊗ c ⟶ b̂ ⟶ a ⊗ c` of `a ⊗ c` that is the dual morphism `ĝ` of `g` followed by
`f`.  Here `ĝ : a ⊗ c ⟶ b̂` is the dual `(ĉ ⊗ â)^ ⟶ b̂` of `g`, the dual of `ĉ ⊗ â` being
identified with `a ⊗ c` by the pivotal isomorphisms of `a` and of `c` and the canonical
isomorphism between the dual of a tensor product and the tensor product of the duals in the
opposite order.

See more: barrett-westbury-pl-invariants p.12
Convention: the value is an endomorphism of the unit object, a scalar when these are the scalars of the ground field. The dual `x̂` is Mathlib's right dual `xᘁ`, and `x ≅ xᘁᘁ` is the pivotal isomorphism, an equality in the source. Defined in all pivotal categories; the source's is spherical. -/
def trianglePairing {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c) (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    End (𝟙_ C) :=
  leftTrace (((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫
    (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫ rightAdjointMate g ≫ f)

end PivotalCategoryB

end CategoryTheory
