/-
The Frobenius–Perron dimension of a fusion category.
-/
import Canon.TensorCat.FPdim

/-!
# The Frobenius–Perron dimension of a fusion category

* `TensorCat.fusionFPdim k C`: the real number `FPdim(C)`, the sum of the squares of the
  Frobenius–Perron dimensions of the simple objects of the fusion category `C`, one for each
  isomorphism class.

`Sanity.lean` shows that any representatives of the classes may be taken, that the number is at
least the number of classes with equality exactly for pointed categories, and computes it for
vector spaces, representations of finite groups, Fibonacci and Tambara–Yamagami categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The **Frobenius–Perron dimension** `FPdim(C)` of a fusion category `C`: the real number
`∑ FPdim(X)²`, the sum of the squares of the Frobenius–Perron dimensions of the simple objects
`X` of `C`, with one object for each isomorphism class.  Here `FPdim(X)` is the greatest
non-negative real eigenvalue of multiplication by the class of `X` on the Grothendieck ring of
`C`.  It is the number `TensorCat.FPdimCat k C`.

See more: dgno-braided-fusion-i p.8
See more: rowell-wang-math-tqc p.13
Convention: the ground field `k` of the fusion category is algebraically closed, as in the sources; a fusion category has finitely many classes of simple objects, so the sum is finite. -/
noncomputable def fusionFPdim (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : ℝ :=
  FPdimCat k C

end TensorCat
