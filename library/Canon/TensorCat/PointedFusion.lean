/-
Pointed fusion categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Invertible

/-!
# Pointed fusion categories

* `TensorCat.IsPointedFusion k C`: the `k`-linear monoidal category `C` is a fusion category
  over `k` in which every simple object is invertible.

`Sanity.lean` has the examples (vector spaces; vector spaces graded by a finite group, with the
two invertible simple objects of the group of order two), the non-examples (the representations
of the dihedral group of order six, the spaces graded by an infinite group), the description by
Frobenius–Perron dimensions, and the theorem that the pointed fusion categories over an
algebraically closed field are the categories of vector spaces graded by a finite group.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A `k`-linear monoidal category `C` is a **pointed fusion category** over the field `k` when
it is a fusion category over `k` and every simple object of `C` is invertible.

Convention: `k` is any field; the source fixes an algebraically closed field of characteristic `0`, over which the clause `End 𝟙 = k` of a fusion category says that the unit object is simple.

See more: dgno-braided-fusion-i p.2
See more: rowell-wang-math-tqc p.13
See more: dgno-braided-fusion-i p.2
See more: rowell-wang-math-tqc p.13 -/
def IsPointedFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsFusion k C ∧ IsPointed C

end TensorCat
