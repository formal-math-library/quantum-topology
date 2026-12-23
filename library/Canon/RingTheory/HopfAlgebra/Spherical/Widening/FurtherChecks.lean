import Canon.RingTheory.HopfAlgebra.Spherical
import Mathlib.RingTheory.HopfAlgebra.GroupLike

universe u v

namespace HopfAlgebra

open CategoryTheory

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- A pivotal element `w` is a unit with two-sided inverse its antipode:
`w γ(w) = 1` and `γ(w) w = 1`, from `w` being group-like.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
theorem PivotalElement.val_mul_antipode (w : PivotalElement k U) :
    w.val * antipode k w.val = 1 ∧ antipode k w.val * w.val = 1 :=
  ⟨w.isGroupLikeElem.mul_antipode_cancel, w.isGroupLikeElem.antipode_mul_cancel⟩

/-- The element `w` of a spherical structure is a unit with two-sided inverse its antipode:
`w γ(w) = 1` and `γ(w) w = 1`, so `γ(w) = w⁻¹` in the trace condition.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
theorem SphericalElement.val_mul_antipode [Module.Finite k U] (w : SphericalElement k U) :
    w.val * antipode k w.val = 1 ∧ antipode k w.val * w.val = 1 :=
  w.toPivotalElement.val_mul_antipode

/-- An endomorphism `θ : X ⟶ X` in `FDRep k U`, as used in the trace condition of a spherical
structure, commutes with the action: `θ ∘ ρ(a) = ρ(a) ∘ θ` for every `a`.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
theorem SphericalElement.endo_comm (X : FDRep k U) (θ : X ⟶ X) :
    ∀ a : U, θ.toLinearMap ∘ₗ X.ρ a = X.ρ a ∘ₗ θ.toLinearMap :=
  θ.comm

/-- The converse constructor: a `k`-linear map `f` of `X` with `f ∘ ρ(a) = ρ(a) ∘ f` for every
`a` is an endomorphism `X ⟶ X` in `FDRep k U`, whose underlying map is `f`.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
def SphericalElement.endOfComm (X : FDRep k U) (f : X →ₗ[k] X)
    (h : ∀ a : U, f ∘ₗ X.ρ a = X.ρ a ∘ₗ f) : X ⟶ X :=
  FDRep.Hom.mk f h

/-- The endomorphism built from a commuting linear map `f` has underlying map `f`.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
theorem SphericalElement.endOfComm_toLinearMap (X : FDRep k U) (f : X →ₗ[k] X)
    (h : ∀ a : U, f ∘ₗ X.ρ a = X.ρ a ∘ₗ f) :
    (SphericalElement.endOfComm X f h).toLinearMap = f :=
  rfl

/-- The endomorphisms `X ⟶ X` in `FDRep k U` are `End_U(V)`: a `k`-linear map `f` of `X` underlies
an endomorphism exactly when `f ∘ ρ(a) = ρ(a) ∘ f` for every `a`.
Module: `Canon.RingTheory.HopfAlgebra.Spherical`.
Catalogue: qt-def-spherical-hopf-algebra. -/
theorem SphericalElement.exists_endo_iff (X : FDRep k U) (f : X →ₗ[k] X) :
    (∃ θ : X ⟶ X, θ.toLinearMap = f) ↔ ∀ a : U, f ∘ₗ X.ρ a = X.ρ a ∘ₗ f := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact θ.comm
  · intro h
    exact ⟨SphericalElement.endOfComm X f h, rfl⟩

end HopfAlgebra
