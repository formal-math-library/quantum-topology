import Canon.Other.Proofs.Lemmas.Skein.PointRemoval
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Faithful

/-!
# Linear forms on the skeins of the three-sphere

The skein module of the three-sphere is that of space, which is spanned by the empty link. So a
linear form on it is the bracket of the link read in space times its value on the empty link.

## Main results

* `Canon.Skein.SpaceBracket.sphereForm_eq_mul`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A skein of space is its bracket times the empty link. -/
theorem eq_spaceBracket_smul_empty (x : SkeinModule (standardOrientation 3) R A) :
    x = spaceBracket A x •
      SkeinModule.mk (standardOrientation 3) R A
      (FramedLink.emptyLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
  refine sub_eq_zero.1 (eq_zero_of_spaceBracket_eq_zero ?_)
  rw [map_sub, map_smul, spaceBracket_empty, smul_eq_mul, mul_one, sub_self]

/-- A linear form on the skeins of the three-sphere is, on a skein of space, the bracket times its
value on the empty link. -/
theorem sphereForm_eq_mul (Φ : SkeinModule (ManifoldOrientation.sphere 3) R A →ₗ[R] R)
    (x : SkeinModule (standardOrientation 3) R A) :
    Φ (SkeinModule.map R A contMDiff_toSphereThree toSphereThree_injective
        preservesOrientationAt_toSphereThree x) =
      spaceBracket A x *
        Φ (SkeinModule.mk (ManifoldOrientation.sphere 3) R A
          (FramedLink.emptyLink (𝓡 3) SphereThree)) := by
  conv_lhs => rw [eq_spaceBracket_smul_empty x]
  rw [map_smul, map_smul, smul_eq_mul]
  congr 1
  refine (congrArg Φ (SkeinModule.map_mk _ _ _ _)).trans
      (congrArg Φ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))))

end Canon.Skein.SpaceBracket

end
