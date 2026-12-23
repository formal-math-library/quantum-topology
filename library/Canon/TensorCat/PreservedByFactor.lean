/-
Objects preserved by a factor of the unit object, and the sets `[s]` of simple objects.
-/
import Canon.TensorCat.ModularFactor

/-!
# Objects preserved by a factor; the sets `[s]`

In a modular tensor category whose unit object is not simple, the unit object is a direct sum
of simple objects, its factors (`TensorCat.UnitFactor`).  An object `T` is preserved by a
factor `s` when `s ⊗ T ≅ T`, and `[s]` stands for a maximal set of simple objects preserved by
`s`, no two of which are isomorphic.

## Main definitions

* `TensorCat.UnitFactor.IsPreserved s T`: the object `T` is preserved by the factor `s`.
* `TensorCat.UnitFactor.IsPreservedSimples s S`: the set `S` of objects is a set `[s]`.
-/

namespace TensorCat

namespace UnitFactor

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- An object `T` is preserved by the factor `s` when the tensor product `s ⊗ T` is isomorphic
to `T`; the first factor of the tensor product is the underlying object of `s`, a simple
subobject of the unit object.

See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.45
Convention: stated for a factor of any monoidal category with zero morphisms; the hypotheses of the source on the category (a modular tensor category over an algebraically closed field) are dropped. -/
def IsPreserved (s : UnitFactor C) (T : C) : Prop :=
  Nonempty ((s.subobject : C) ⊗ T ≅ T)

/-- A set `S` of objects is a set `[s]` for the factor `s` when it is a maximal set of simple
objects preserved by `s`, no two of which are isomorphic: every member of `S` is a simple
object preserved by `s`, two distinct members of `S` are not isomorphic, and no set of objects
with these two properties contains `S` strictly.

See more: bdsv-modular-categories-bordism p.2
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.45
See more: bdsv-modular-categories-bordism p.2
Convention: stated for a factor of any monoidal category with zero morphisms, the hypotheses of the source on the category being dropped; the source fixes one such set and writes the factor in square brackets for it, here every such set qualifies, and the members of any two are isomorphic. -/
def IsPreservedSimples (s : UnitFactor C) (S : Set C) : Prop :=
  Maximal (fun S : Set C => (∀ P ∈ S, Simple P ∧ s.IsPreserved P) ∧
    S.Pairwise fun P Q => IsEmpty (P ≅ Q)) S

end UnitFactor

end TensorCat
