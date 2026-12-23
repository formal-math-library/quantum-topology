/-
Integral fusion categories: fusion categories all of whose objects have an integer for
Frobenius–Perron dimension.
-/
import Canon.TensorCat.FPdim

/-!
# Integral fusion categories

* `TensorCat.IsIntegralFusionCategory k C`: the fusion category `C` over the field `k` is
  integral, that is, the Frobenius–Perron dimension of each of its objects is an integer.

`Sanity.lean` links this property of a fusion category with `TensorCat.IsIntegral`, the same
condition stated for a linear monoidal category together with its being a fusion category, and
carries the examples over: vector spaces, representations of a finite group, pointed fusion
categories and Tambara–Yamagami categories of a group of square order are integral; the Ising
and the Fibonacci categories are not.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A fusion category `C` over a field `k` is **integral** when the Frobenius–Perron dimension
`FPdim X` of each object `X` of `C`, a real number, is an integer.

The condition is asked of all objects. Since the dimension is additive and every object of a
fusion category is a direct sum of simple objects, it is enough to ask it of the simple ones.
A fusion category whose own dimension `FPdimCat k C` is an integer is called weakly integral;
an integral fusion category is weakly integral, and not conversely.

Convention: that `C` is a fusion category over `k` is the hypothesis `IsFusion k C`; the field `k` is arbitrary, where the sources take it algebraically closed.

See more: dgno-braided-fusion-i p.12
See more: egno-tensor-categories p.302
See more: dgno-braided-fusion-i p.12
See more: egno-tensor-categories p.302 -/
def IsIntegralFusionCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : Prop :=
  ∀ X : C, ∃ n : ℤ, FPdim X = n

end TensorCat
