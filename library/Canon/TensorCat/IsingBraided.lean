/-
Ising braided categories.
-/
import Canon.TensorCat.FPdim
import Canon.TensorCat.Invertible
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Ising braided categories

A braided fusion category is an Ising braided category when the fusion category that remains
after its braiding is forgotten is an Ising category: it has Frobenius–Perron dimension `4`
and is not pointed.

* `TensorCat.IsIsingBraided k C`: the braided fusion category `C` over `k` is an Ising braided
  category.

The fusion rules that this forces (`TensorCat.IsIsing`) are not part of the definition; that
the two agree is a theorem, proved with the tests.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A braided fusion category `C` over an algebraically closed field `k` is an Ising braided
category when, its braiding forgotten, it is an Ising category: the Frobenius–Perron dimension
of `C` is `4` and `C` is not pointed, that is, not every simple object of `C` is invertible.
The braiding is part of the setting and does not enter the condition.

Convention: the field is algebraically closed of any characteristic; the source works in characteristic zero.

See more: dgno-braided-fusion-i p.81
See more: dgno-braided-fusion-i p.81 -/
def IsIsingBraided (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] :
    Prop :=
  FPdimCat k C = 4 ∧ ¬ IsPointed C

end TensorCat
