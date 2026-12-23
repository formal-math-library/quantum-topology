import Canon.TensorCat.FPdim
import Canon.TensorCat.GlobalDim

/-!
# Pseudounitary fusion categories

* `TensorCat.IsPseudounitary C`: the fusion category `C` over `ℂ` has its global dimension
  equal to its Frobenius–Perron dimension.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- A fusion category `C` over `ℂ` is pseudounitary when its global dimension
`TensorCat.globalDim ℂ C` equals its Frobenius–Perron dimension `TensorCat.FPdimCat ℂ C`.

Convention: the predicate is stated for every `ℂ`-linear monoidal category with right duals and says that it is a fusion category with equal dimensions.

See more: nrwz-higher-central-charges p.7 -/
def IsPseudounitary (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] : Prop :=
  ∃ _ : IsFusion ℂ C, globalDim ℂ C = (FPdimCat ℂ C : ℂ)

end TensorCat
