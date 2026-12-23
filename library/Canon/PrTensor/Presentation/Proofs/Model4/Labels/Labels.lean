import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictImages

/-!
# The labels of strict cells along a map

Along a map from the space at one point of a diagram of 4-uple spaces to another 4-uple space,
strict cells of a sub-4-category give objects and arrows of the iterated spaces of arrows of the
target: the labels of a presentation there.

## Main definitions

* `BraidedDualizability.BrTensModel.StrictCells4.labelObj`, `labelOne`, `labelTwo`, `labelThree`,
  `labelFour`: the labels.
* `BraidedDualizability.BrTensModel.StrictCells4.mapsObj_labelOne` and its companions: the labels
  are the images of the strict cells.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor (SubBrTens)

namespace BraidedDualizability.BrTensModel.StrictCells4

variable {k : Type u} [Field k] {S : SubBrTens k} {X : Canon.GammaSpace.{u + 1} 4}
  {W : NUpleSimplicialSpace.{u + 1} 4} (K : StrictCells4 S X) (φ : X.level 1 ⟶ W)
  {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F G : S.Three M N}

/-- The label of a braided tensor category. -/
abbrev labelObj (A : S.Obj) : W.Obj :=
  objMap φ (K.obj A)

/-- The label of a central algebra. -/
abbrev labelOne (C : S.One A B) :
    Obj (n := 2 + 1) (W.homSpace (K.labelObj φ A) (K.labelObj φ B)) :=
  objMap (m := 2 + 1) (homToMap φ _ _) (K.one C)

/-- The label of a centered bimodule category. -/
abbrev labelTwo (M : S.Two C D) :
    Obj (n := 1 + 1) ((W.homSpace (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C)
      (K.labelOne φ D)) :=
  objMap (m := 1 + 1) (homToMap (homToMap φ _ _) _ _) (K.two M)

/-- The label of a centered bimodule functor. -/
abbrev labelThree (F : S.Three M N) :
    Obj (n := 0 + 1) (((W.homSpace (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C)
      (K.labelOne φ D)).homSpace (K.labelTwo φ M) (K.labelTwo φ N)) :=
  objMap (m := 0 + 1) (homToMap (homToMap (homToMap φ _ _) _ _) _ _) (K.three F)

/-- The label of a bimodule transformation. -/
abbrev labelFour (η : F.1 ⟶ G.1) :
    ((((W.homSpace (K.labelObj φ A) (K.labelObj φ B)).homSpace (K.labelOne φ C)
      (K.labelOne φ D)).homSpace (K.labelTwo φ M) (K.labelTwo φ N)).homSpace
        (K.labelThree φ F) (K.labelThree φ G)).Obj :=
  objMap (homToMap (homToMap (homToMap (homToMap φ _ _) _ _) _ _) _ _) (K.four η)

/-- Objects have their labels as images. -/
theorem mapsObj_labelObj (A : S.Obj) : MapsObj φ (K.obj A) (K.labelObj φ A) := rfl

/-- Central algebras have their labels as images. -/
theorem mapsObj_labelOne (C : S.One A B) : MapsObj (n := 2 + 1)
    (homToMapOfEq φ (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B)) (K.one C)
    (K.labelOne φ C) :=
  mapsObj_homToMap (n := 3) rfl (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B) (K.one C)

/-- Centered bimodule categories have their labels as images. -/
theorem mapsObj_labelTwo (M : S.Two C D) : MapsObj (n := 1 + 1)
    (homToMapOfEq (homToMapOfEq φ (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B))
      (K.mapsObj_labelOne φ C) (K.mapsObj_labelOne φ D)) (K.two M) (K.labelTwo φ M) :=
  mapsObj_homToMap (n := 2) (homToMapOfEq_eq_homToMap (n := 3) rfl (K.mapsObj_labelObj φ A)
    (K.mapsObj_labelObj φ B)) (K.mapsObj_labelOne φ C) (K.mapsObj_labelOne φ D) (K.two M)

/-- Centered bimodule functors have their labels as images. -/
theorem mapsObj_labelThree (F : S.Three M N) : MapsObj (n := 0 + 1)
    (homToMapOfEq (homToMapOfEq (homToMapOfEq φ (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B))
      (K.mapsObj_labelOne φ C) (K.mapsObj_labelOne φ D)) (K.mapsObj_labelTwo φ M)
        (K.mapsObj_labelTwo φ N)) (K.three F) (K.labelThree φ F) :=
  mapsObj_homToMap (n := 1) (homToMapOfEq_eq_homToMap (n := 2) (homToMapOfEq_eq_homToMap (n := 3)
    rfl (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B)) (K.mapsObj_labelOne φ C)
      (K.mapsObj_labelOne φ D)) (K.mapsObj_labelTwo φ M) (K.mapsObj_labelTwo φ N) (K.three F)

/-- Bimodule transformations have their labels as images. -/
theorem mapsObj_labelFour (η : F.1 ⟶ G.1) : MapsObj
    (homToMapOfEq (homToMapOfEq (homToMapOfEq (homToMapOfEq φ (K.mapsObj_labelObj φ A)
      (K.mapsObj_labelObj φ B)) (K.mapsObj_labelOne φ C) (K.mapsObj_labelOne φ D))
        (K.mapsObj_labelTwo φ M) (K.mapsObj_labelTwo φ N)) (K.mapsObj_labelThree φ F)
          (K.mapsObj_labelThree φ G)) (K.four η) (K.labelFour φ η) :=
  mapsObj_homToMap (n := 0) (homToMapOfEq_eq_homToMap (n := 1) (homToMapOfEq_eq_homToMap (n := 2)
    (homToMapOfEq_eq_homToMap (n := 3) rfl (K.mapsObj_labelObj φ A) (K.mapsObj_labelObj φ B))
    (K.mapsObj_labelOne φ C) (K.mapsObj_labelOne φ D)) (K.mapsObj_labelTwo φ M)
      (K.mapsObj_labelTwo φ N)) (K.mapsObj_labelThree φ F) (K.mapsObj_labelThree φ G) (K.four η)

end BraidedDualizability.BrTensModel.StrictCells4

end
