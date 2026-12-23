/-
The twisted Alexander polynomials of a space are invariant under homotopy equivalences.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.HomotopyInvariance
import Canon.Lemmas.RingTheory.ModuleOrderTransport

/-!
# Homotopy equivalences

* **Homotopy invariance.**  For a homotopy equivalence `e : N ≃ₕ N'` (Mathlib's
  `ContinuousMap.HomotopyEquiv`) and `φ`, `ρ` a class and a representation of the fundamental
  group of `N'` at `e x₀`, the twisted Alexander modules of `N` at `x₀` for the pull-backs of
  `φ` and `ρ` along `FundamentalGroup.map e x₀` are isomorphic to those of `N'`, and the twisted
  Alexander polynomials are the same
  (`TwistedAlexanderB.nonempty_module_linearEquiv_of_homotopyEquiv`,
  `TwistedAlexanderB.isModuleOrder_homotopyEquiv_iff`).
* **Products with a contractible space.**  For a contractible space `W`, the twisted Alexander
  polynomials of `W × N` for the pull-backs of `φ` and `ρ` along the projection are those of
  `N` (`TwistedAlexanderB.isModuleOrder_prod_contractible_iff`).
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial

section HomotopyEquiv

variable {N N' : Type} [TopologicalSpace N] [TopologicalSpace N'] {R V : Type} [CommRing R]
  [AddCommGroup V] [Module R V]

/-- **Homotopy equivalences, for the modules.**  Let `e` be a homotopy equivalence from `N` to
`N'`, `x₀` a point of `N`, and `φ`, `ρ` a class and a representation of the fundamental group of
`N'` at `e x₀`.  The twisted Alexander module of `N` at `x₀`, for `φ` and `ρ` pulled back along
the homomorphism of fundamental groups induced by `e`, is isomorphic to the twisted Alexander
module of `N'` at `e x₀` for `φ` and `ρ`. -/
theorem nonempty_module_linearEquiv_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv N N')
    (x₀ : N) (φ : FundamentalGroup N' (e.toFun x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (e.toFun x₀)) V) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module (φ.comp (FundamentalGroup.map e.toFun x₀))
        (ρ.comp (FundamentalGroup.map e.toFun x₀)) i
      ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ρ i) :=
  ⟨(AlgebraicTopology.homotopyEquivTwistedHomologyIso R[T;T⁻¹] e x₀
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **Invariance under homotopy equivalences.**  Let `e` be a homotopy equivalence from `N` to
`N'`, `x₀` a point of `N`, and `φ`, `ρ` a class and a representation of the fundamental group of
`N'` at `e x₀`.  The twisted Alexander polynomials of `N` at `x₀`, for `φ` and `ρ` pulled back
along the homomorphism of fundamental groups induced by `e`, are the twisted Alexander
polynomials of `N'` at `e x₀` for `φ` and `ρ`. -/
theorem isModuleOrder_homotopyEquiv_iff (e : ContinuousMap.HomotopyEquiv N N')
    (x₀ : N) (φ : FundamentalGroup N' (e.toFun x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (e.toFun x₀)) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder (φ.comp (FundamentalGroup.map e.toFun x₀))
        (ρ.comp (FundamentalGroup.map e.toFun x₀)) i Δ ↔
      IsModuleOrder φ ρ i Δ := by
  obtain ⟨l⟩ := nonempty_module_linearEquiv_of_homotopyEquiv e x₀ φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv l h,
    fun h => Module.IsOrderB.map_linearEquiv l.symm h⟩

variable {W : Type} [TopologicalSpace W] [ContractibleSpace W]

/-- **Products with a contractible space, for the modules.**  Let `W` be a contractible space
and `φ`, `ρ` a class and a representation of the fundamental group of `N` at `x₀`.  The twisted
Alexander module of `W × N` at `(w, x₀)`, for `φ` and `ρ` pulled back along the projection to
`N`, is isomorphic to the twisted Alexander module of `N` for `φ` and `ρ`. -/
theorem nonempty_module_linearEquiv_prod_contractible (w : W) (x₀ : N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module
        (φ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀)))
        (ρ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀))) i
      ≃ₗ[R[T;T⁻¹]] TwistedAlexanderB.module φ ρ i) :=
  ⟨(AlgebraicTopology.sndTwistedHomologyIso R[T;T⁻¹] w x₀
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **Products with a contractible space.**  Let `W` be a contractible space and `φ`, `ρ` a
class and a representation of the fundamental group of `N` at `x₀`.  The twisted Alexander
polynomials of `W × N` at `(w, x₀)`, for `φ` and `ρ` pulled back along the projection to `N`,
are the twisted Alexander polynomials of `N` for `φ` and `ρ`. -/
theorem isModuleOrder_prod_contractible_iff (w : W) (x₀ : N)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsModuleOrder
        (φ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀)))
        (ρ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀))) i Δ ↔
      IsModuleOrder φ ρ i Δ := by
  obtain ⟨l⟩ := nonempty_module_linearEquiv_prod_contractible w x₀ φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv l h,
    fun h => Module.IsOrderB.map_linearEquiv l.symm h⟩

end HomotopyEquiv

end TwistedAlexanderB
