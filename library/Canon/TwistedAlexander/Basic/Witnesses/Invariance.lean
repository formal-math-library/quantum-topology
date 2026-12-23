/-
The twisted Alexander polynomials of a space do not depend on the base point and are invariant
under homeomorphisms.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.LiftedFunctoriality
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# Base points and homeomorphisms

The twisted Alexander modules and polynomials of `(N, φ, ρ)` are defined with a base point `x₀`
of `N`, for a class `φ` and a representation `ρ` of the fundamental group at `x₀`.

* **Base point.**  A path `p` from `x₀` to `x₁` gives Mathlib's isomorphism
  `FundamentalGroup.fundamentalGroupMulEquivOfPath p` from the fundamental group at `x₀` to the
  one at `x₁`, `g ↦ p⁻¹ · g · p`.  For `φ` and `ρ` given at `x₁`, the twisted Alexander modules
  of `N` at `x₀` for the pull-backs of `φ` and `ρ` along this isomorphism are isomorphic to
  those at `x₁` for `φ` and `ρ`, and the twisted Alexander polynomials are the same
  (`TwistedAlexanderB.nonempty_module_linearEquiv_of_path`,
  `TwistedAlexanderB.isModuleOrder_basePoint_iff`).  For a path connected space
  this holds for any two base points
  (`TwistedAlexanderB.isModuleOrder_pathConnected_iff`).
* **Homeomorphisms.**  For a homeomorphism `h : N ≃ₜ N'` and `φ`, `ρ` given on the fundamental
  group of `N'` at `h x₀`, the twisted Alexander modules of `N` at `x₀` for the pull-backs of
  `φ` and `ρ` along `FundamentalGroup.map h x₀` are isomorphic to those of `N'`, and the twisted
  Alexander polynomials are the same
  (`TwistedAlexanderB.nonempty_module_linearEquiv_of_homeomorph`,
  `TwistedAlexanderB.isModuleOrder_homeomorph_iff`).
-/

open scoped LaurentPolynomial

open CategoryTheory

namespace TwistedAlexanderB

variable {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] {R V : Type} [CommRing R]
  [AddCommGroup V] [Module R V]

/-- **Independence of the base point, for the modules.**  Let `p` be a path from `x₀` to `x₁`
and let `φ`, `ρ` be a class and a representation of the fundamental group at `x₁`.  The twisted
Alexander module at the base point `x₀`, for `φ` and `ρ` pulled back along the isomorphism
`g ↦ p⁻¹ · g · p` of the fundamental groups, is isomorphic to the twisted Alexander module at
`x₁` for `φ` and `ρ`. -/
theorem nonempty_module_linearEquiv_of_path {x₀ x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₁) V) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module
        (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom)
        (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) i
      ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ρ i) :=
  ⟨(AlgebraicTopology.basePointTwistedHomologyIso R[T;T⁻¹] p
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **Independence of the base point.**  Let `p` be a path from `x₀` to `x₁` and let `φ`, `ρ`
be a class and a representation of the fundamental group at `x₁`.  The twisted Alexander
polynomials of `N` at the base point `x₀`, for `φ` and `ρ` pulled back along the isomorphism
`g ↦ p⁻¹ · g · p` of the fundamental groups, are the twisted Alexander polynomials at `x₁` for
`φ` and `ρ`. -/
theorem isModuleOrder_basePoint_iff {x₀ x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₁) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder
        (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom)
        (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) i Δ ↔
      IsModuleOrder φ ρ i Δ := by
  obtain ⟨e⟩ := nonempty_module_linearEquiv_of_path p φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- **Any two base points of a path connected space.**  For a path connected space `N` and base
points `x₀`, `x₁`, the twisted Alexander polynomials at `x₀`, for `φ` and `ρ` pulled back along
Mathlib's isomorphism `FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x₁`, are the
twisted Alexander polynomials at `x₁` for `φ` and `ρ`. -/
theorem isModuleOrder_pathConnected_iff [PathConnectedSpace N] (x₀ x₁ : N)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₁) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder
        (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x₁).toMonoidHom)
        (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x₁).toMonoidHom)
        i Δ ↔
      IsModuleOrder φ ρ i Δ :=
  isModuleOrder_basePoint_iff (PathConnectedSpace.somePath x₀ x₁) φ ρ i Δ

/-- **Homeomorphisms, for the modules.**  Let `h : N ≃ₜ N'` be a homeomorphism, `x₀` a point of
`N`, and `φ`, `ρ` a class and a representation of the fundamental group of `N'` at `h x₀`.  The
twisted Alexander module of `N` at `x₀`, for `φ` and `ρ` pulled back along the homomorphism of
fundamental groups induced by `h`, is isomorphic to the twisted Alexander module of `N'` at
`h x₀` for `φ` and `ρ`. -/
theorem nonempty_module_linearEquiv_of_homeomorph (h : N ≃ₜ N') (x₀ : N)
    (φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (h x₀)) V) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀))
        (ρ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) i
      ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ρ i) :=
  ⟨(AlgebraicTopology.homeomorphTwistedHomologyIso R[T;T⁻¹] h x₀
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **Invariance under homeomorphisms.**  Let `h : N ≃ₜ N'` be a homeomorphism, `x₀` a point of
`N`, and `φ`, `ρ` a class and a representation of the fundamental group of `N'` at `h x₀`.  The
twisted Alexander polynomials of `N` at `x₀`, for `φ` and `ρ` pulled back along the homomorphism
of fundamental groups induced by `h`, are the twisted Alexander polynomials of `N'` at `h x₀`
for `φ` and `ρ`. -/
theorem isModuleOrder_homeomorph_iff (h : N ≃ₜ N') (x₀ : N)
    (φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (h x₀)) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀))
        (ρ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) i Δ ↔
      IsModuleOrder φ ρ i Δ := by
  obtain ⟨e⟩ := nonempty_module_linearEquiv_of_homeomorph h x₀ φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

end TwistedAlexanderB
