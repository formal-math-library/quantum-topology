import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Canon.CategoryTheory.Monoidal.Spherical.Basic.Sanity
import Mathlib.Algebra.Field.ZMod


namespace QT.Witnesses.CategoryTheory.Monoidal.Spherical.Basic

open _root_.CategoryTheory _root_.CategoryTheory.SphericalSanity

abbrev VecZ2 := Tw ℚ (Multiplicative (ZMod 2)) 1

lemma one_sq (g : Multiplicative (ZMod 2)) :
    (1 : Multiplicative (ZMod 2) →* ℚˣ) g * (1 : Multiplicative (ZMod 2) →* ℚˣ) g =
      1 := by
  simp

theorem isSpherical_vecZ2 : PivotalCategory.IsSpherical VecZ2 := isSpherical_tw one_sq

theorem isAdditiveSpherical_vecZ2 : PivotalCategory.IsAdditiveSpherical VecZ2 ℚ :=
  isAdditiveSpherical_tw one_sq

theorem isNondegenerateSpherical_vecZ2 : PivotalCategory.IsNondegenerateSpherical VecZ2 ℚ :=
  isNondegenerateSpherical_tw one_sq

theorem isSphericalSubcategory_projective_z2 :
    letI : LeftRigidCategory (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
      BraidedCategory.leftRigidCategoryOfRightRigidCategory
    ObjectProperty.IsSphericalSubcategory
      (fun X : FDRep (ZMod 2) (Multiplicative (ZMod 2)) => Projective X) :=
  isSphericalSubcategory_projective_fdRep (ZMod 2) (Multiplicative (ZMod 2))



end QT.Witnesses.CategoryTheory.Monoidal.Spherical.Basic
