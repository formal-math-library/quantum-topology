import Canon.TensorCat.TubeCategory
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Excitations in the bulk of a Levin–Wen model

A point excitation in the bulk is seen on a circle around it, and the string nets on the annulus
act on its states. The category of excitations is the completion of the tube category under
finite sums and idempotents.

## Main definitions

* `StringNet.BulkExcitation`: this category.
-/

universe w v u

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- The category of point excitations in the bulk of the Levin–Wen model of the spherical fusion
category `C`: the completion of the tube category of `C` under finite sums and idempotents.

See more: kirillov-string-net-turaev-viro p.18
Convention: the completion is taken as idempotents of matrices over the tube category. -/
noncomputable def BulkExcitation (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] :
    Cat.{max u v, max 1 u v} :=
  Cat.of (Idempotents.Karoubi (Mat_ (TubeCat k C)))

end StringNet
