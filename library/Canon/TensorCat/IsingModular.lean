/-
Ising categories, defined by their Frobenius–Perron dimension, and Ising modular categories.
-/
import Canon.TensorCat.FPdim
import Canon.TensorCat.Invertible
import Canon.TensorCat.Modular

/-!
# Ising categories by their dimension, and Ising modular categories

* `CategoryTheory.IsIsingFusion k C`: `C` is a fusion category over the algebraically closed
  field `k` whose Frobenius–Perron dimension is `4` and which is not pointed.
* `CategoryTheory.IsIsingModular k θ`: the braided category `C` with the ribbon structure `θ`
  is a modular category, and `C` is an Ising category in the sense above.

The fusion categories of the first kind are those with three simple objects `𝟙`, `δ`, `X` and
`X ⊗ X ≅ 𝟙 ⊕ δ`; the tests prove this.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory TensorCat

/-- A `k`-linear monoidal category `C` over an algebraically closed field `k` is an Ising
category when it is a fusion category over `k` whose Frobenius–Perron dimension
`FPdimCat k C`, the sum of the squares of the Frobenius–Perron dimensions of its simple
objects, one from each isomorphism class, is `4`, and which is not pointed: some simple
object of `C` is not invertible.

Convention: the ground field is algebraically closed, of any characteristic; the predicate is stated for every `k`-linear monoidal category and says that the category is a fusion category over `k` with the two properties.

See more: dgno-braided-fusion-i p.81 -/
def IsIsingFusion (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ _ : IsFusion k C, FPdimCat k C = 4 ∧ ¬ IsPointed C

/-- A braided `k`-linear monoidal category `C` with duals and an automorphism `θ` of its
identity functor is an Ising modular category when `C` with the ribbon structure `θ` is a
modular category and `C`, the braiding and `θ` being forgotten, is an Ising category: a fusion
category of Frobenius–Perron dimension `4` that is not pointed.

Convention: the ribbon structure of the modular category is its twist `θ`, as for `TensorCat.IsModular`; the ground field is algebraically closed, of any characteristic.

See more: dgno-braided-fusion-i p.81 -/
def IsIsingModular (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsModular k θ ∧ IsIsingFusion k C

end CategoryTheory
