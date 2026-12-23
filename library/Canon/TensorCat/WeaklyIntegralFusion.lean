/-
Weak integrality as a property of a fusion category.
-/
import Canon.TensorCat.FPdim

/-!
# Weakly integral fusion categories

`TensorCat.IsWeaklyIntegralFusion k C`: the fusion category `C` over the algebraically closed
field `k` has an integer as Frobenius–Perron dimension.

The fusion hypothesis is an instance argument here; `TensorCat.IsWeaklyIntegral` is the same
property with the fusion hypothesis as part of the statement, for every linear monoidal
category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A fusion category `C` over an algebraically closed field `k` is weakly integral when the
real number `FPdimCat k C`, the sum of the squares `FPdim(X)²` with one simple object `X` from
each isomorphism class, is the image of an integer.

Nothing is asked of the dimensions of the single objects: they may be irrational, as in the
Ising categories, where one simple object has dimension `√2` and the sum of squares is `4`.

See more: dgno-braided-fusion-i p.12
See more: egno-tensor-categories p.302 -/
def IsWeaklyIntegralFusion (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : Prop :=
  ∃ n : ℤ, FPdimCat k C = n

end TensorCat
