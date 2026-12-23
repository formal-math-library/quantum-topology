/-
The dagger on the formal finite direct sums of objects of a category with a dagger.
-/
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.Lemmas.TensorCat.Unitary

/-!
# The dagger of formal direct sums

The category `CategoryTheory.Mat_ C` has the finite families of objects of `C`, read as formal
direct sums, as objects and the matrices of morphisms of `C` as morphisms.  A dagger on `C` extends
to it.

## Main definition

* `Published3.matDagger C`: the dagger of `Mat_ C`.
-/

open CategoryTheory TensorCat DaggerCategory

namespace Published3

attribute [local instance] matCompletionLinear

/-- The dagger on the formal finite direct sums of objects of a complex linear category `C` with a
dagger. The dagger of a matrix of morphisms is the transposed matrix of the daggers.

See more: standard textbooks
Convention: only the dagger is given; if `C` is a unitary category, the formal direct sums are one when a sum of morphisms `f† ∘ f` vanishes for zero morphisms alone. -/
@[reducible] def matDagger (C : Type*) [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] : DaggerCategory (Mat_ C) where
  dagger :=
    { toFun F j i := dagger (F i j)
      map_add' F G := Mat_.hom_ext _ _ fun j i => map_add dagger (F i j) (G i j)
      map_smul' c F := Mat_.hom_ext _ _ fun j i => dagger_smul c (F i j) }
  dagger_comp F G := Mat_.hom_ext _ _ fun k i =>
    (map_sum dagger _ _).trans (Finset.sum_congr rfl fun j _ => dagger_comp (F i j) (G j k))
  dagger_dagger F := Mat_.hom_ext _ _ fun i j => dagger_dagger (F i j)

end Published3
