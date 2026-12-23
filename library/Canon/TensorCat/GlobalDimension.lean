/-
The global dimension `D` of a spherical fusion category: a square root of the sum of the
squares of the dimensions of the simple objects.
-/
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The global dimension `D` of a spherical fusion category

* `TensorCat.IsGlobalDimension k C D`: the scalar `D` is a square root of the sum, over the
  classes of simple objects of the spherical fusion category `C` over `k`, of the squares of
  their dimensions.

The sum itself, for every fusion category, is `TensorCat.globalDim`; `Sanity.lean` compares
the two, proves that a global dimension exists over an algebraically closed field, is unique up
to sign and is not zero in characteristic zero, and computes the global dimensions of vector
spaces, of the vector spaces graded by a finite group, with a spherical structure that has a
negative dimension, and of the representations of the dihedral group of order six.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A scalar `D` of the field `k` is a **global dimension** of the spherical fusion category
`C` over `k` when `D ^ 2 = ∑ d_X ^ 2`, where `X` runs over the chosen representatives of the
isomorphism classes of simple objects of `C` and `d_X ∈ k` is the categorical dimension of `X`:
`D` is a square root in `k` of the sum of the squares of the dimensions of the simple objects.

Convention: `k` is any field; the source's field is algebraically closed of characteristic `0`, where a square root exists and is not `0`. The source fixes one square root; here every square root is a global dimension. In a fusion category the sum is finite and each `dim X` is a scalar: no default `0` occurs.

See more: kirillov-balsam-turaev-viro-extended-tqft p.2
See more: kirillov-balsam-turaev-viro-extended-tqft p.2 -/
def IsGlobalDimension (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]
    [PivotalCategoryB C] [IsSpherical C] (D : k) : Prop :=
  D ^ 2 = ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2

end TensorCat
