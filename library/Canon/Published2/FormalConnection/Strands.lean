/-
The formal connection form on the complement of strands.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# The formal connection form on the complement of strands

A strand `f` in the product of the complex plane and a line of heights passes through the point
`z_f(t)` at the height `t`, and carries an element `Θ_f(t)` of an algebra, such as a series in
noncommuting variables. On the complement of finitely many such strands there is the form
`ω = (2πi)⁻¹ ∑_f ε_f Θ_f(t) d log (z - z_f(t))`, where `ε_f` is the direction of the strand. If every
`Θ_f` is parallel along its strand, the equation `dI = ω I` is integrable; its solutions along loops
give power series invariants of the strands.

## Main definitions

* `Published2.FormalConnection.strandForm ε z Θ`: the form of the strands `z_f` with the directions
  `ε_f` and the elements `Θ_f`.
-/

namespace Published2.FormalConnection

/-- The **connection form of strands** `z_f` in the product of the complex plane and the line of
heights, with the directions `ε_f = ±1` and the coefficients `Θ_f`:
`ω = (2πi)⁻¹ ∑_f ε_f Θ_f(t) d log (z - z_f(t))`. Its value at the point `(z, t)` on the tangent
vector `(v, s)` is `(2πi)⁻¹ ∑_f ε_f (v - s z_f'(t)) / (z - z_f(t)) Θ_f(t)`.

Original citation: Lin, Power series expansions and invariants of links.
See more: standard notion (Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev Knot Invariants,
arXiv:1103.5628, Sections 12.1 and 12.2.3 (after Lin, 1997))
Convention: the coefficients lie in any complex vector space, such as the series in noncommuting variables given by the coefficients of all words. On a strand, outside the domain of the form, its term is zero. -/
noncomputable def strandForm {F A : Type*} [Fintype F] [AddCommGroup A] [Module ℂ A] (ε : F → ℤˣ)
    (z : F → ℝ → ℂ) (Θ : F → ℝ → A) (q : ℂ × ℝ) : ℂ × ℝ →ₗ[ℝ] A :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ f, ((ε f : ℤ) : ℂ) • (q.1 - z f q.2)⁻¹ •
    (LinearMap.fst ℝ ℂ ℝ - (LinearMap.snd ℝ ℂ ℝ).smulRight (deriv (z f) q.2)).smulRight (Θ f q.2)

end Published2.FormalConnection
