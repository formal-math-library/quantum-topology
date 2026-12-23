import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.TensorCat.DrinfeldCenter

/-!
# Half-braidings on the lines of a pointed category

A central element `z` of a group `A` and a character `χ` of `A` give an object of the Drinfeld
centre of the skeletal pointed category `TensorCat.PointedSkel k A`: the object `z`, across which
the object `a` is moved by the scalar `χ a`.

The group of units of the field with five elements serves as an example with dimensions other than
one: with the pivotal structure of its identity character, the line of `a` has dimension `a⁻¹`.
-/

namespace Published.TubeAlgebra

open CategoryTheory MonoidalCategory TensorCat

universe w u

variable {k : Type w} [CommRing k] {A : Type u} [Group A]

/-- The half-braiding of the line of a central element `z` of a group that a character `χ` of the
group gives: the line of `a` is moved across by the scalar `χ a`. -/
def charHalfBraiding (z : A) (hz : ∀ a, z * a = a * z) (χ : A →* kˣ) :
    HalfBraiding (⟨z⟩ : PointedSkel k A) where
  β U := PointedSkel.scalarIso (hz U.as) (χ U.as)
  monoidal U U' := PointedSkel.hom_ext (by simp)
  naturality {U U'} f := PointedSkel.hom_ext (by
    by_cases h : U.as = U'.as
    · simp [h, mul_comm]
    · simp [PointedSkel.val_eq_zero f h])

/-- The line of a central element of a group, with the half-braiding of a character, as an object of
the Drinfeld centre. -/
def charLine (z : A) (hz : ∀ a, z * a = a * z) (χ : A →* kˣ) : DrinfeldCenter (PointedSkel k A) :=
  DrinfeldCenter.mk ⟨z⟩ (charHalfBraiding z hz χ)

/-- The pivotal structure, on the lines labelled by the units of the field with five elements, in
which the line of `a` has dimension `a⁻¹`. -/
@[reducible] def unitsPivotal : PivotalCategoryB (PointedSkel (ZMod 5) (ZMod 5)ˣ) :=
  PointedSkel.charPivotal (MonoidHom.id (ZMod 5)ˣ)

end Published.TubeAlgebra
