import Canon.Lemmas.ConfigurationSpace.ConfigurationCohomology
import Canon.Lemmas.Links3.Braid.ArnoldLift

/-!
# Arnold's homomorphism

The classes `ω_ij` of the differences of two of `n` distinct points of the plane satisfy Arnold's
relations, so they define a homomorphism from Arnold's algebra to the integral cohomology ring of
the space of these configurations.

## Main definitions

* `Published3.arnoldHom n`: the homomorphism that sends the generator `e_ij` to `ω_ij`.
-/

open AlgebraicTopology Braid

noncomputable section

namespace Published3

/-- The class of the difference of two points is the class of its direction. -/
theorem arnoldClass_eq_directionClass {n : ℕ} (i j : Fin n) :
    arnoldClass i j = ConfigurationSpace.pairClass ℤ n i j := by
  by_cases h : i = j
  · rw [h, ConfigurationSpace.pairClass_self]
    exact dif_pos rfl
  · rw [ConfigurationSpace.pairClass_of_ne ℤ n h, arnoldClass, dif_neg h, puncturedPlaneClass_eq,
      ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl

/-- The classes `ω_ij` satisfy Arnold's relations in the cohomology ring. -/
theorem isArnoldFamily_arnoldClass (n : ℕ) :
    IsArnoldFamily (A := singularCohomologyRing ℤ (TopCat.configurationSpace (Fin n) ℂ))
      fun i j => DirectSum.of
        (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
        (arnoldClass i j) := by
  have e : (arnoldClass : Fin n → Fin n → _) = ConfigurationSpace.pairClass ℤ n :=
    funext fun i => funext fun j => arnoldClass_eq_directionClass i j
  rw [e]
  exact
    { symm := fun i j => congrArg _ (ConfigurationSpace.pairClass_comm ℤ n i j)
      diag := fun i =>
        (congrArg _ (ConfigurationSpace.pairClass_self ℤ n i)).trans (AddMonoidHom.map_zero _)
      sq := ConfigurationSpace.pairClass_mul_self ℤ n
      anticomm := fun i j k l => ofDegreeOne_mul_comm ℤ _ _
      threeTerm := fun i j k => ConfigurationSpace.pairClass_three_term ℤ n }

/-- **Arnold's homomorphism**, from Arnold's algebra `A_n` to the integral cohomology ring of the
space of `n` distinct ordered points of the plane: the homomorphism of `ℤ`-algebras that sends the
generator `e_ij` to the class `ω_ij` of the difference of two points, an element of degree one.

See more: standard textbooks
Convention: `ω_ij` is normalised to be integral, as the class of `(1/2πi) d log (z_i - z_j)`. -/
def arnoldHom (n : ℕ) :
    ArnoldAlgebra n →ₐ[ℤ] singularCohomologyRing ℤ (TopCat.configurationSpace (Fin n) ℂ) :=
  (IsArnoldFamily.lift (A := singularCohomologyRing ℤ (TopCat.configurationSpace (Fin n) ℂ))
    (ω := fun i j => DirectSum.of
      (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
      (arnoldClass i j))
    (isArnoldFamily_arnoldClass n)).toRingHom.toIntAlgHom

end Published3
