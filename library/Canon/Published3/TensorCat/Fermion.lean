/-
Fermions, and the category of super vector spaces.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.SymmetricBraided

/-!
# Fermions and super vector spaces

A fermion of a braided category is a simple object of order two whose braiding with itself is `-1`.
The category of super vector spaces is the symmetric fusion category whose only simple objects are
the unit object and a fermion.

## Main definitions

* `Published3.IsFermion f`: the object `f` is a fermion.
* `Published3.IsSuperVectorCategory k C`: the braided category `C` is the category of super vector
  spaces over `k`.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory

/-- An object `f` of a braided category is a **fermion**: it is simple, its tensor square is the
unit object, and the braiding of `f` with itself is `-1`. The odd line is the fermion of the
category of super vector spaces.

See more: lan-kong-wen-modular-extensions p.20
Convention: `C` is any preadditive braided category; over a field of characteristic `2`, where `-1 = 1`, the unit object is a fermion too. -/
def IsFermion {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
    (f : C) : Prop :=
  Simple f ∧ Nonempty (f ⊗ f ≅ 𝟙_ C) ∧ (β_ f f).hom = -𝟙 (f ⊗ f)

/-- The braided category `C` is the **category of super vector spaces** over the field `k`: it is a
symmetric fusion category with exactly two simple objects up to isomorphism, the unit object and a
fermion.

See more: lan-kong-wen-modular-extensions p.20
Convention: `k` is any field, the complex numbers in the source. -/
def IsSuperVectorCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  TensorCat.IsFusion k C ∧ TensorCat.IsSymmetricBraided C ∧
    ∃ f : C, IsFermion f ∧ IsEmpty (f ≅ 𝟙_ C) ∧
      ∀ S : C, Simple S → Nonempty (S ≅ 𝟙_ C) ∨ Nonempty (S ≅ f)

end Published3
