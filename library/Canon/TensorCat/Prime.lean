/-
Prime modular categories.
-/
import Canon.TensorCat.Modular
import Canon.TensorCat.ModularSubcategory

/-!
# Prime modular categories

A modular category is prime when it is not the category of vector spaces and its only modular
subcategories are the trivial one and the category itself.

A subcategory is given by the property `P : ObjectProperty C` of its objects, as in
`TensorCat.IsThickMonoidal`; the modular subcategories are those of
`TensorCat.IsModularSubcategory`, in the file `Canon.TensorCat.ModularSubcategory`.

## Main definitions

* `TensorCat.IsPrimeModular k θ`: the category is a prime modular category.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided `k`-linear monoidal category with duals and twist `θ` is a prime modular category
when it is modular, it has a simple object that is not isomorphic to the unit object (it is
not the category of vector spaces), and each of its modular subcategories either is trivial,
in that all its simple objects are isomorphic to the unit object, or contains every object.

Convention: the category of vector spaces is not prime, as in the cited survey (Müger's Definition 4.4 does not exclude it); the trivial subcategory and the category itself are modular subcategories and are allowed; the source's "contains no modular subcategories" is read as "no others".

See more: rowell-wang-math-tqc p.40 -/
def IsPrimeModular (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsModular k θ ∧ (∃ X : C, Simple X ∧ IsEmpty (X ≅ 𝟙_ C)) ∧
    ∀ P : ObjectProperty C, IsModularSubcategory k θ P →
      (∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C)) ∨ ∀ X : C, P X

end TensorCat
