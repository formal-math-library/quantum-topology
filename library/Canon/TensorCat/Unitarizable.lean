import Canon.TensorCat.UnitaryEquivalence

/-!
# Categories that admit a unitary structure

A dagger is extra structure on a category, given on its objects and morphisms.  Whether some
category equivalent to a given one carries a positive dagger compatible with the monoidal
structure is on the contrary a property, which passes along equivalences.

## Main definitions

* `TensorCat.IsUnitarizable X`: the monoidal category `X` is, up to tensor equivalence, a unitary
  fusion category.
* `TensorCat.IsUnitarizableModular X`: the braided category `X` is, up to braided equivalence, a
  unitary modular category.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (X : Type u) [Category.{v} X] [Preadditive X] [Linear ℂ X] [MonoidalCategory X]

/-- A `ℂ`-linear monoidal category `X` is a **unitarizable fusion category** when it is tensor
equivalent to a unitary fusion category: a fusion category with a dagger that respects the
tensor product, has unitary associator and unitors, and is positive in the sense of
C*-categories.

See more: reutter-uniqueness-unitary-structure p.1
Convention: a positive `*`-structure is read up to tensor equivalence, as a property of fusion categories (p.2): the unitary category may have other objects, sought in the universes of `X`. Unitary is C*, as on p.6. Stated for every linear monoidal category; such an `X` is then fusion. -/
def IsUnitarizable : Prop :=
  ∃ (U : Type u) (_ : Category.{v} U) (_ : Preadditive U) (_ : Linear ℂ U)
    (_ : MonoidalCategory U) (_ : IsFusion ℂ U) (_ : DaggerCategory U),
    IsCStarFusion U ∧ IsTensorEquivalent ℂ U X

/-- A `ℂ`-linear braided monoidal category `X` **is a unitary modular category up to
equivalence** when it is braided equivalent to a unitary modular category with positive dagger:
a unitary fusion category with unitary braiding whose Müger centre is trivial.

See more: lan-kong-wen-modular-extensions p.14
See more: reutter-uniqueness-unitary-structure p.2
Convention: the property of a braided category behind the source's structure, read up to braided equivalence and in the universes of `X`. The dagger is C*-positive, as for `TensorCat.IsUnitarizable`. A unitary modular category is a non-degenerate unitary braided fusion category, as in Lan–Kong–Wen. -/
def IsUnitarizableModular [BraidedCategory X] : Prop :=
  ∃ (U : Type u) (_ : Category.{v} U) (_ : Preadditive U) (_ : Linear ℂ U)
    (_ : MonoidalCategory U) (_ : BraidedCategory U) (_ : IsFusion ℂ U) (_ : DaggerCategory U),
    IsUnitaryModular U ∧ IsCStarFusion U ∧ IsBraidedEquivalent ℂ U X

end TensorCat
