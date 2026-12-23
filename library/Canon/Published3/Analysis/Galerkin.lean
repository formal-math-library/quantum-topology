/-
Galerkin approximations of an evolution equation.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Galerkin approximations

The Faedo–Galerkin method replaces an evolution equation `du/dt = G t u` for functions on a space by
a system of ordinary differential equations: a finite family of functions `e i` is chosen that is
orthonormal in `L²`, such as trigonometric functions on a torus, and the equation is asked for the
projections to their span only.

## Main definitions

* `Published3.galerkinField μ e G t`: the vector field of this system, on the coefficients.
* `Published3.IsGalerkinApproximation μ e G J u₀ u`: the function `u` is the approximate solution
  with the initial value `u₀`.
-/

namespace Published3

open MeasureTheory

variable {X F κ : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype κ]

/-- The vector field of the Galerkin method for the equation `du/dt = G t u`, at the time `t`. The
coefficients `c` stand for the function `∑ cᵢ eᵢ`, the right-hand side is evaluated on it, and the
result is projected to the span of the functions `eⱼ`: the coefficient with the index `j` is
`∫ eⱼ G(t, ∑ cᵢ eᵢ) dμ`.

See more: standard notion (Hunter, Notes on Partial Differential Equations, §6.4)
Convention: the functions `eᵢ` are real and meant to be orthonormal in `L²(μ)`; the values of the unknown function lie in a real Banach space, so that the coefficients are vectors; integrals that do not exist count as 0. -/
noncomputable def galerkinField [CompleteSpace F] (μ : Measure X) (e : κ → X → ℝ)
    (G : ℝ → (X → F) → X → F) (t : ℝ) (c : κ → F) (j : κ) : F :=
  ∫ x, e j x • G t (fun y => ∑ i, e i y • c i) x ∂μ

/-- The function `u` of time and place is the Galerkin approximation, for the times in an interval
`J` that begins at 0, of the solution of `du/dt = G t u` with the initial value `u₀`. The functions
`eᵢ` are orthonormal in `L²(μ)`, and `u t = ∑ cᵢ(t) eᵢ`, where the coefficients solve the system
`dc/dt = galerkinField μ e G t c` and start at those of the projection of `u₀`,
`cⱼ(0) = ∫ eⱼ u₀ dμ`. The integrals `∫ eⱼ u₀ dμ` and `∫ eⱼ G(t, u t) dμ` must exist.

See more: standard notion (Hunter, Notes on Partial Differential Equations, §6.4)
Convention: the functions `eᵢ` are real; `J` is an interval that begins at 0, where the derivative is one-sided. -/
def IsGalerkinApproximation [CompleteSpace F] (μ : Measure X) (e : κ → X → ℝ)
    (G : ℝ → (X → F) → X → F) (J : Set ℝ) (u₀ : X → F) (u : ℝ → X → F) : Prop :=
  (J.OrdConnected ∧ IsLeast J 0) ∧
    (∃ h : ∀ i, MemLp (e i) 2 μ, Orthonormal ℝ fun i => (h i).toLp (e i)) ∧
    (∀ j, Integrable (fun x => e j x • u₀ x) μ) ∧
    (∀ t ∈ J, ∀ j, Integrable (fun x => e j x • G t (u t) x) μ) ∧
    ∃ c : ℝ → κ → F, (∀ j, c 0 j = ∫ x, e j x • u₀ x ∂μ) ∧
      ∀ t ∈ J, HasDerivWithinAt c (galerkinField μ e G t (c t)) J t ∧
        u t = fun x => ∑ i, e i x • c t i

end Published3
