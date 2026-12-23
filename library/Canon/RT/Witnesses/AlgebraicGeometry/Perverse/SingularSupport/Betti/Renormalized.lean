import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# The cotangent bundle of a smooth affine scheme

On smooth affine charts over `ℚ` the cotangent bundle that a Betti sheaf theory takes for its
singular supports is the spectrum of the symmetric algebra of the vector fields.  The symmetric
algebra of the differential forms gives the tangent bundle instead.
-/

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Renormalized

open CategoryTheory _root_.AlgebraicGeometry
open scoped KaehlerDifferential

/-- The cotangent bundle `T*(Spec R) = Spec (Sym_R T_R)` of an affine `ℚ`-scheme that is smooth,
where `T_R` are the derivations of `R`, its vector fields. -/
noncomputable def affineCotangent (R : Type) [CommRing R] [Algebra ℚ R] : Scheme.{0} :=
  Spec (CommRingCat.of (SymmetricAlgebra R (Derivation ℚ R R)))

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- The sections of the cotangent bundle of a smooth affine scheme are the differential forms. -/
theorem existsUnique_form_of_section [Algebra.Smooth ℚ R]
    (s : SymmetricAlgebra R (Derivation ℚ R R) →ₐ[R] R) :
    ∃! ω : Ω[R⁄ℚ], ∀ D : Derivation ℚ R R,
      s (SymmetricAlgebra.ι R _ D) = D.liftKaehlerDifferential ω := by
  let e := KaehlerDifferential.linearMapEquivDerivation (M := R) ℚ R
  obtain ⟨ω, hω, h⟩ := (Module.evalEquiv R Ω[R⁄ℚ]).bijective.existsUnique
    (SymmetricAlgebra.lift.symm s ∘ₗ e.toLinearMap)
  refine ⟨ω, fun D => ?_, fun ω' h' => h ω' (LinearMap.ext fun f => ?_)⟩
  · exact ((LinearMap.congr_fun hω (e.symm D)).trans
      (congrArg (SymmetricAlgebra.lift.symm s) (e.apply_symm_apply D))).symm
  · exact ((h' (e f)).trans (LinearMap.congr_fun (e.symm_apply_apply f) ω')).symm

/-- The sections of `Spec (Sym_R Ω)` are the vector fields, so this is the tangent bundle and not
the cotangent bundle. -/
theorem existsUnique_derivation_of_section (s : SymmetricAlgebra R Ω[R⁄ℚ] →ₐ[R] R) :
    ∃! D : Derivation ℚ R R, ∀ f, s (SymmetricAlgebra.ι R _ (KaehlerDifferential.D ℚ R f)) = D f :=
  ⟨(KaehlerDifferential.linearMapEquivDerivation ℚ R) (SymmetricAlgebra.lift.symm s),
    fun _ => rfl, fun _ hD => Derivation.ext fun f => (hD f).symm⟩

end RT.Witnesses.AlgebraicGeometry.Perverse.SingularSupport.Betti.Renormalized
