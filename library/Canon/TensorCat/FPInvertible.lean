import Canon.TensorCat.FPdim

/-!
# Invertible objects by Frobenius–Perron dimension

An object of a fusion category is invertible when its Frobenius–Perron dimension is `1`.

* `TensorCat.IsFPInvertible V`: `FPdim V = 1`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

/-- An object `V` of a monoidal category with zero morphisms is invertible, in the sense of
Frobenius–Perron dimension, when `FPdim V = 1`: the largest non-negative real eigenvalue
`TensorCat.FPdim V` of multiplication by the class of `V` on the Grothendieck ring is `1`.

See more: rowell-wang-math-tqc p.13
See more: rowell-wang-math-tqc p.13
Convention: stated for every object of every monoidal category with zero morphisms, with the value of `TensorCat.FPdim`; the source takes a fusion category, where this is the largest real eigenvalue of the matrix of multiplication by the class of `V` in the basis of classes of simple objects. -/
def IsFPInvertible {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
    (V : C) : Prop :=
  FPdim V = 1

end TensorCat
