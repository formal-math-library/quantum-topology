/-
Sanity checks for the theta series of a coset of a lattice.
-/
import Canon.NumberTheory.ModularForms.LatticeTheta
import Canon.Published2.CosetTheta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The theta series of a coset of a lattice: sanity checks

* For the integers in the real line the series is Jacobi's theta function.
* The series depends on the coset only.
* For an integral form on an abstract lattice the series at `x = 0` is the library's theta series
  of the lattice.
* The value for a single vector.
-/

namespace Published2.CosetTheta.Tests

open scoped Real
open Complex

/-- For the coset `{1}` of the trivial lattice in the real line the value at `τ = 1` is `-1`. -/
theorem thetaSeries_bot : thetaSeries QuadraticMap.sq (⊥ : Submodule ℤ ℝ) 1 1 = -1 := by
  rw [thetaSeries, tsum_fintype,
    Fintype.sum_eq_single 0 fun l hl => absurd (Subsingleton.elim l 0) hl]
  simp [exp_pi_mul_I]

/-- For the integers in the real line the series is a value of Jacobi's theta function of two
variables, up to a factor. -/
theorem thetaSeries_int (x : ℝ) (τ : ℂ) :
    thetaSeries QuadraticMap.sq (Submodule.span ℤ {(1 : ℝ)}) x τ =
      exp (π * I * τ * x ^ 2) * jacobiTheta₂ (x * τ) τ := by
  rw [thetaSeries, jacobiTheta₂, ← tsum_mul_left,
    ← (LinearEquiv.toSpanNonzeroSingleton ℤ ℝ 1 one_ne_zero).toEquiv.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← exp_add]
  congr 1
  simp [QuadraticMap.sq]
  ring

/-- The series depends on the coset only. -/
theorem thetaSeries_add {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (L : Submodule ℤ V) (x : V) (l : L) (τ : ℂ) :
    thetaSeries Q L (x + l) τ = thetaSeries Q L x τ := by
  rw [thetaSeries, thetaSeries,
    ← (Equiv.addLeft l).tsum_eq fun m : L => exp (π * I * τ * Q (x + m))]
  exact tsum_congr fun m => by simp [add_assoc]

/-- For the image of an abstract lattice with an integral form the series at `x = 0` is the theta
series of the lattice. -/
theorem thetaSeries_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) (f : L →ₗ[ℤ] V)
    (hf : Function.Injective f) (hQ : ∀ l, Q (f l) = B l l) (τ : ℂ) :
    thetaSeries Q (LinearMap.range f) 0 τ = B.thetaSeries τ := by
  rw [thetaSeries, LinearMap.BilinForm.thetaSeries,
    ← (LinearEquiv.ofInjective f hf).toEquiv.tsum_eq]
  exact tsum_congr fun l => by simp [hQ]; ring_nf

end Published2.CosetTheta.Tests
