/-
The tangent spaces of the irreducible locus as first cohomology spaces.
-/
import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.TraceCharts
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# The tangent spaces of the irreducible locus

A crossed homomorphism `u` at a representation `ρ` is a first order deformation
`δ ↦ exp (t u(δ)) ρ(δ)`, and a principal one moves `ρ` inside its conjugacy class.  When the
irreducible locus is a manifold in trace coordinates, the deformation moves the trace of `δ` at
the rate `Re tr (u(δ) ρ(δ))`, and this identifies the first cohomology with the tangent space at
the class of `ρ`.

## Main definitions

* `SU2Rep.FirstCohomology ρ`: the space `H¹(Γ; su(2)_{Ad ρ})`.
* `SU2Rep.IsTangentMap x Φ`: `Φ` is the identification of this space with the tangent space of
  the irreducible locus at `x`, the class of `ρ`.
-/

open Matrix
open scoped Manifold

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The **first cohomology** `H¹(Γ; su(2)_{Ad ρ})`: crossed homomorphisms `Γ → su(2)` for the
adjoint action through `ρ`, modulo the principal ones.  Its dimension is `SU2Rep.h1 ρ`.

See more: goldman-symplectic-nature p.6
Convention: the group is SU(2), the coefficients are real; for a flat connection with holonomy `ρ` on an aspherical manifold with fundamental group `Γ` this stands for the twisted de Rham cohomology in degree one. -/
def FirstCohomology (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Type _ :=
  cocycles ρ ⧸ (coboundaries ρ).submoduleOf (cocycles ρ)

noncomputable instance (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    AddCommGroup (FirstCohomology ρ) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

noncomputable instance (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Module ℝ (FirstCohomology ρ) :=
  inferInstanceAs (Module ℝ (_ ⧸ _))

/-- The isomorphism `Φ` is the **identification of `H¹(Γ; su(2)_{Ad ρ})` with the tangent space**
at `x`, the class of the irreducible representation `ρ`: the class of a crossed homomorphism `u`
goes to the velocity of the first order deformation `δ ↦ (1 + t u(δ)) ρ(δ)`, that is to the
tangent vector along which the trace function of every `δ` changes at the rate
`Re tr (u(δ) ρ(δ))`.

See more: goldman-symplectic-nature p.6
See more: goldman-symplectic-nature p.4
Convention: stated where the irreducible locus is an `n`-manifold in trace coordinates, whose tangent vectors are told apart by the trace functions; deformations are written with `u` on the left of `ρ`, as in the source. -/
def IsTangentMap {n : ℕ} [HasTraceCharts Γ n] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (x : irreducibleLocus Γ) (Φ : FirstCohomology ρ ≃ₗ[ℝ] TangentSpace (𝓡 n) x) : Prop :=
  (x : RepSpace Γ) = RepSpace.mk ρ ∧ ∀ (u : cocycles ρ) (δ : Γ),
    mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace δ z.1) x
        (Φ (Submodule.Quotient.mk u)) =
      (((u : Γ → Matrix (Fin 2) (Fin 2) ℂ) δ * (ρ δ).1).trace).re

end SU2Rep
