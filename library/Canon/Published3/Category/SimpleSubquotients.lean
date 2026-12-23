import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Objects with given simple subquotients

A subquotient of an object `X` is a quotient of a subobject of `X`. In an abelian category in which
every object has finite length, the simple subquotients of `X` are the simple quotients
`X₁ / X₀, …, Xₙ / Xₙ₋₁` of its Jordan–Hölder series `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ = X`. A set of
isomorphism classes of simple objects thus gives a full subcategory, which is closed under
subobjects, quotients and extensions.

## Main definition

* `Published3.simpleSubquotientsIn S`: the objects whose simple subquotients belong to `S`.
-/

universe v u

namespace Published3

open CategoryTheory CategoryTheory.Limits TensorCat

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The full subcategory of `C` on the objects `X` whose simple subquotients belong to the set `S`
of isomorphism classes of simple objects: whenever `B` is a subobject of `X` and `B ⟶ Z` is an
epimorphism to a simple object `Z`, the class of `Z` lies in `S`.

See more: egno-tensor-categories p.157
Convention: the source takes for `C` a module category and for `S` an equivalence class of simple objects; here `S` is any set of classes. -/
def simpleSubquotientsIn (S : Set (SimpleClass C)) : ObjectProperty C := fun X =>
  ∀ (B Z : C) [Simple Z] (i : B ⟶ X) (p : B ⟶ Z), Mono i → Epi p → SimpleClass.mk Z ∈ S

end Published3
