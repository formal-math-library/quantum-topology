/-
Prime modular tensor categories.
-/
import Canon.TensorCat.Prime

/-!
# Prime modular tensor categories

A modular tensor category is prime when it is not the category of vector spaces and its only
modular subcategories are the trivial one and the category itself.

## Main definitions

* `CategoryTheory.BraidedCategory.IsPrimeModular k θ`: the braided `k`-linear monoidal
  category with duals and twist `θ` is a prime modular tensor category.  It is
  `TensorCat.IsPrimeModular k θ`, the condition of Müger's decomposition theorem, under the
  name that the classification of modular tensor categories of small rank uses.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A braided `k`-linear monoidal category with duals and twist `θ` is a *prime modular tensor
category* when it is a modular tensor category, it is not the category of vector spaces, and
its only modular subcategories are the trivial one and the category itself.  Here the
category is not the category of vector spaces when it has a simple object that is not
isomorphic to the unit object; a subcategory is the full subcategory on a class of objects,
modular for the restricted braiding and twist, and it is trivial when all its simple objects
are isomorphic to the unit object.

Convention: the category of vector spaces, whose only modular subcategory is itself, is not prime; the trivial subcategory and the category itself are modular subcategories of every modular tensor category, so primality forbids all others.

See more: rowell-wang-math-tqc p.40 -/
def BraidedCategory.IsPrimeModular (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  TensorCat.IsPrimeModular k θ

end CategoryTheory
