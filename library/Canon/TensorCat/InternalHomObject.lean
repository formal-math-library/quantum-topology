/-
Objects that represent the morphisms out of an acted object: internal Hom objects.
-/
import Canon.TensorCat.InternalHom

/-!
# Internal Hom objects of a module category

Let a monoidal category `C` act on a category `M`, the action of an object `X` of `C` on an
object `N` of `M` being written `X ⊙ₗ N`. For two objects `M₁` and `M₂` of `M`, the assignment
`X ↦ Hom(X ⊙ₗ M₁, M₂)` is a contravariant functor on `C`. An object `H` of `C` is an internal Hom
from `M₁` to `M₂` when it represents this functor: there are bijections between the morphisms
`X ⊙ₗ M₁ ⟶ M₂` of `M` and the morphisms `X ⟶ H` of `C`, natural in `X`.

## Main definition

* `TensorCat.IsInternalHomObject C M₁ M₂ H`: the object `H` of `C` is an internal Hom from `M₁`
  to `M₂`. The representing bijections are the data of `TensorCat.InternalHom`; the predicate
  says that `H` is the object of such data.

For a finite multitensor category acting on a module category the functor is representable,
so that every two objects have an internal Hom; in general a representing object need not
exist in `C`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

/-- The object `H` of the monoidal category `C` is an internal Hom from `M₁` to `M₂`, two objects
of a category `M` on which `C` acts from the left: `H` represents the contravariant functor
that sends an object `X` of `C` to the set of morphisms `X ⊙ₗ M₁ ⟶ M₂`. That is, there are
bijections between the morphisms `X ⊙ₗ M₁ ⟶ M₂` of `M` and the morphisms `X ⟶ H` of `C`, one
for each object `X` of `C`, natural in `X`: the object `H` is the object of an internal Hom
`TensorCat.InternalHom C M₁ M₂`.

Convention: `C` is any monoidal category acting on any category, where the source takes a finite multitensor category over a field and a module category over it; the bijections are bijections of sets, which are linear of themselves when the action is linear in the acting variable.

See more: egno-tensor-categories p.164
See more: cooke-excision-skein-categories p.34
See more: egno-tensor-categories p.164 -/
def IsInternalHomObject (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction C M] (M₁ M₂ : M) (H : C) : Prop :=
  ∃ h : InternalHom C M₁ M₂, h.obj = H

end TensorCat
