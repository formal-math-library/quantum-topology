/-
The charge conjugation matrix of a multifusion category.
-/
import Canon.TensorCat.Simples
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The charge conjugation matrix

The labels of a multifusion category `C` are the isomorphism classes of its simple objects,
`TensorCat.SimpleClass C`, and the dual label `ā` of a label `a` is the class of the duals of
the objects of `a`, `TensorCat.SimpleClass.dual`.

* `TensorCat.chargeConjugationMatrix k C`: the square matrix indexed by the labels whose entry
  at `(a, b)` is `1` when `b = ā` and `0` otherwise.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

open Classical in
/-- The charge conjugation matrix of a multifusion category `C` over `k`: the square matrix
indexed by the isomorphism classes of simple objects of `C` whose entry at `(a, b)` is
`δ_{ā,b}`, that is `1` when `b` is the dual class `ā` of `a` and `0` for every other `b`.

Convention: the source's labels are those of a unitary modular category over `ℂ`; only the labels and their duals enter, so the matrix is taken for every multifusion category over a field `k`, with its entries `0` and `1` in `k`.

See more: kitaev-anyons p.88
See more: kitaev-anyons p.88 -/
noncomputable def chargeConjugationMatrix (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultifusion k C] :
    Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun a b => if SimpleClass.dual k a = b then 1 else 0

end TensorCat
