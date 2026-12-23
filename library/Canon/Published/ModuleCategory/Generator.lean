import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Generators of a module category

Let `M` be a module category over a monoidal category `C`. An object `m` of `M` yields the objects
`X ⊙ₗ m` for `X` in `C` and their quotients. If every object of `M` arises in this way, then `m`
generates `M`, and under a condition of exactness `M` is the category of modules over the internal
endomorphisms of `m`.

## Main definitions

* `Published.ModuleCategory.IsGenerator C m`: the object `m` generates the module category.
-/

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- The object `m` of a left module category `M` over `C` **generates** it: every object `n` of `M`
is a quotient of `X ⊙ₗ m` for some object `X` of `C`, that is, there is an epimorphism from
`X ⊙ₗ m` onto `n`. This is condition (ii) of Theorem 7.10.1 in the source.

See more: egno-tensor-categories p.167 -/
def IsGenerator (C : Type*) [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
    [MonoidalLeftAction C M] (m : M) : Prop :=
  ∀ n : M, ∃ (X : C) (p : X ⊙ₗ m ⟶ n), Epi p

end Published.ModuleCategory
