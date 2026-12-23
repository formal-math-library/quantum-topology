/-
Square roots of `f† ∘ f` for intertwiners of unitary representations.
-/
import Canon.TensorCat.Witnesses.UnitaryRep
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Square roots of positive intertwiners

For a linear map `f : X ⟶ Y` of finite-dimensional Hilbert spaces the positive square root `g` of
`f† ∘ f` is self-adjoint and commutes with every endomorphism of `X` that commutes with
`f† ∘ f`. So for an intertwiner `f` of unitary representations of a group the square root is an
intertwiner, and `f† ∘ f = g† ∘ g` holds in the category of unitary representations.

## Main results

* `TensorCat.FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute`: the square root of
  `f† ∘ f` and its commutant.
* `TensorCat.UnitaryRep.exists_comp_adjoint_eq`: `f† ∘ f = g† ∘ g` for an endomorphism `g` of the
  source of an intertwiner `f`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory

namespace FdHilb

/-- The square root of a positive operator and its commutant: for every linear map `f : X ⟶ Y`
of finite-dimensional Hilbert spaces there is a self-adjoint endomorphism `g` of `X` with
`f† ∘ f = g ∘ g` that commutes with every endomorphism of `X` commuting with `f† ∘ f`. -/
theorem exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute {X Y : FdHilb} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, adjoint g = g ∧ f ≫ adjoint f = g ≫ g ∧
      ∀ u : X ⟶ X, u ≫ f ≫ adjoint f = (f ≫ adjoint f) ≫ u → u ≫ g = g ≫ u := by
  have : CompleteSpace X := FiniteDimensional.complete ℂ X
  have : CompleteSpace Y := FiniteDimensional.complete ℂ Y
  let f' : X →ₗ[ℂ] Y := f
  let F : X →L[ℂ] Y := LinearMap.toContinuousLinearMap f'
  let A : X →L[ℂ] X := ContinuousLinearMap.adjoint F ∘L F
  have h0 : (0 : X →L[ℂ] X) ≤ A :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).2
      (ContinuousLinearMap.isPositive_adjoint_comp_self F)
  let B : X →L[ℂ] X := CFC.sqrt A
  have hbb : B * B = A := CFC.sqrt_mul_sqrt_self A h0
  have hsa : ContinuousLinearMap.adjoint B = B :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have h1 : LinearMap.adjoint f' ∘ₗ f' = (A : X →ₗ[ℂ] X) := by
    rw [LinearMap.adjoint_eq_toCLM_adjoint]
    rfl
  refine ⟨(B : X →ₗ[ℂ] X), ?_, ?_, fun u hu => ?_⟩
  · change LinearMap.adjoint (B : X →ₗ[ℂ] X) = (B : X →ₗ[ℂ] X)
    rw [LinearMap.adjoint_eq_toCLM_adjoint]
    exact congrArg (fun c : X →L[ℂ] X => (c : X →ₗ[ℂ] X)) hsa
  · change LinearMap.adjoint f' ∘ₗ f' = (B : X →ₗ[ℂ] X) ∘ₗ (B : X →ₗ[ℂ] X)
    rw [h1, ← hbb]
    rfl
  · let u' : X →ₗ[ℂ] X := u
    let U : X →L[ℂ] X := LinearMap.toContinuousLinearMap u'
    have hu' : (LinearMap.adjoint f' ∘ₗ f') ∘ₗ u' = u' ∘ₗ (LinearMap.adjoint f' ∘ₗ f') := hu
    have hAU : Commute A U := by
      apply ContinuousLinearMap.coe_injective
      change (A : X →ₗ[ℂ] X) ∘ₗ u' = u' ∘ₗ (A : X →ₗ[ℂ] X)
      rw [← h1]
      exact hu'
    have hc : Commute B U := hAU.cfcₙ_nnreal NNReal.sqrt
    exact congrArg (fun c : X →L[ℂ] X => (c : X →ₗ[ℂ] X)) hc.eq

end FdHilb

namespace UnitaryRep

variable {G : Type} [Group G]

/-- For an intertwiner `f : X ⟶ Y` of unitary representations, `f† ∘ f = g† ∘ g` for an
endomorphism `g` of `X`: the positive square root of `f† ∘ f` commutes with the action of the
group, because `f† ∘ f` does. -/
theorem exists_comp_adjoint_eq {X Y : UnitaryRep G} (f : X ⟶ Y) :
    ∃ g : X ⟶ X, f ≫ adjoint f = g ≫ adjoint g := by
  obtain ⟨b, hb, hbb, hcomm⟩ :=
    FdHilb.exists_adjoint_eq_self_and_comp_adjoint_eq_and_commute f.hom.hom
  have hcm : ∀ γ : G, X.obj.ρ γ ≫ b = b ≫ X.obj.ρ γ := fun γ =>
    hcomm (X.obj.ρ γ) ((f ≫ adjoint f).hom.comm γ)
  refine ⟨ObjectProperty.homMk ⟨b, hcm⟩, ?_⟩
  apply ObjectProperty.hom_ext
  apply Action.Hom.ext
  change f.hom.hom ≫ FdHilb.adjoint f.hom.hom = b ≫ FdHilb.adjoint b
  rw [hb, hbb]

end UnitaryRep

end TensorCat
