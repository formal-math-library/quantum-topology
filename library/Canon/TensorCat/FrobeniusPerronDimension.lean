/-
The Frobenius–Perron dimension on a fusion category: of its objects and of the category.
-/
import Canon.TensorCat.FPdim

/-!
# The Frobenius–Perron dimension on a fusion category

* `TensorCat.frobeniusPerronDimension k C`: for a fusion category `C`, the function
  `X ↦ FPdim(X)` on its objects together with the number `FPdim(C)`.

`Sanity.lean` proves that the function on objects is the restriction to the classes of objects of
a unique ring homomorphism `K(C) → ℝ`, that it is the only such restriction without negative
values, and that it is at least `1` on non-zero objects.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The **Frobenius–Perron dimension** on a fusion category `C`, as a pair.

* Its first entry is the function `X ↦ FPdim(X)` on the objects of `C`: the value `FPdim(X)` is
  the largest non-negative real eigenvalue of `[X]`, the matrix of left multiplication by the
  class of `X` on the Grothendieck ring `K(C)` in the basis of the classes of simple objects.
* Its second entry is the number `FPdim(C)`: the sum of `FPdim(X)²` with one term for each
  isomorphism class of simple objects `X` of `C`.

The ground field `k` of the fusion category is algebraically closed, as it is in the sources.

See more: dgno-braided-fusion-i p.8
See more: rowell-wang-math-tqc p.13
See more: dgno-braided-fusion-i p.8
See more: rowell-wang-math-tqc p.13 -/
noncomputable def frobeniusPerronDimension (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    (C → ℝ) × ℝ :=
  (fun X => FPdim X, FPdimCat k C)

end TensorCat
