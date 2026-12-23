/-
The completion of a linear monoidal category under finite direct sums.
-/
import Canon.TensorCat.LinearMonoidalCat
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist

/-!
# The completion of a linear monoidal category under finite direct sums

The completion has the finite families of objects as objects and the matrices of morphisms as
morphisms; the tensor product of two families is the family of the tensor products of their
members.

* `TensorCat.additiveCompletion C`: the completed linear monoidal category.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon matCompletionLinear
  CategoryTheory.Mat_.monoidalLinear_envelope

variable {k : Type w} [Field k]

/-- The category of finite families of objects of `C` and matrices of morphisms, Mathlib's
`CategoryTheory.Mat_ C`. -/
abbrev additiveCompletion.Families (C : LinearMonoidalCat.{w, v, u} k) : Type max u 1 :=
  Mat_ C.carrier

/-- The completion of a linear monoidal category `C` under finite direct sums.  An object is a
finite family `(Xᵢ)` of objects of `C`; a morphism `(Xᵢ) ⟶ (Yⱼ)` is a matrix of morphisms
`Xᵢ ⟶ Yⱼ`, composed by matrix multiplication, with sums and scalar multiples taken entry by
entry; the tensor product of `(Xᵢ)` and `(Yⱼ)` is the family `(Xᵢ ⊗ Yⱼ)` over the pairs.  The
category underneath is Mathlib's `CategoryTheory.Mat_ C`.

See more: standard textbooks -/
def additiveCompletion (C : LinearMonoidalCat.{w, v, u} k) :
    LinearMonoidalCat.{w, v, max u 1} k where
  carrier := additiveCompletion.Families C
  linear := inferInstanceAs (Linear k (additiveCompletion.Families C))
  monoidalCategory := inferInstanceAs (MonoidalCategory (additiveCompletion.Families C))
  monoidalPreadditiveB := inferInstanceAs (MonoidalPreadditive (additiveCompletion.Families C))
  monoidalLinear := inferInstanceAs (MonoidalLinear k (additiveCompletion.Families C))

end TensorCat

end
