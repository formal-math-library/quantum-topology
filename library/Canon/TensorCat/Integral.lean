/-
Integral and weakly integral fusion categories.
-/
import Canon.TensorCat.FPdim

/-!
# Integral and weakly integral fusion categories

* `TensorCat.IsWeaklyIntegral k C`: `C` is a fusion category over the algebraically closed
  field `k` whose Frobenius–Perron dimension is an integer.
* `TensorCat.IsIntegral k C`: `C` is a fusion category over `k` in which the Frobenius–Perron
  dimension of every object is an integer.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A fusion category `C` over an algebraically closed field `k` is weakly integral when its
Frobenius–Perron dimension `FPdimCat k C`, a real number, is an integer.

Convention: the ground field `k` is algebraically closed; the predicate is stated for every `k`-linear monoidal category `C` and says that `C` is a fusion category over `k` whose Frobenius–Perron dimension is an integer.

See more: egno-tensor-categories p.302 -/
def IsWeaklyIntegral (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ _ : IsFusion k C, ∃ n : ℤ, FPdimCat k C = n

/-- A linear monoidal category `C` over a field `k` is integral when it is a fusion category
over `k` in which the Frobenius–Perron dimension `FPdim X` of every object `X`, a real number,
is an integer.

Convention: the predicate is stated for every `k`-linear monoidal category `C` and says that `C` is a fusion category over `k` in which the Frobenius–Perron dimension of every object is an integer.

See more: egno-tensor-categories p.302 -/
def IsIntegral (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ _ : IsFusion k C, ∀ X : C, ∃ n : ℤ, FPdim X = n

end TensorCat
