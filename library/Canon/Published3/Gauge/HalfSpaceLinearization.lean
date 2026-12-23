/-
The linearised Kapustin–Witten equations on the half-space.
-/
import Canon.Gauge.NahmPole
import Canon.Published3.Gauge.NahmPoleField

/-!
# The linearised Kapustin–Witten equations on the half-space

On the half-space `y > 0` of `ℝ⁴` with its flat metric let `(A, φ)` be a connection and a one-form
with values in the Lie algebra.  The equations for `(A + a, φ + ϕ)`, together with the gauge
condition, have a part `L (a, ϕ)` that is linear in `(a, ϕ)`.

## Main definitions

* `Published3.KapustinWitten.halfSpaceLinearization A φ a ϕ`: the function `L (a, ϕ)`.
* `Published3.KapustinWitten.IsLinearizedSolution A φ a ϕ`: the equation `L (a, ϕ) = 0`.
* `Published3.KapustinWitten.nahmPoleLinearization t a ϕ`: the function `L (a, ϕ)` for the Nahm pole
  `A = 0`, `φ = ∑ tₐ dxᵃ / y`.
-/

open scoped ContDiff

noncomputable section

namespace Published3.KapustinWitten

open _root_.KapustinWitten

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The **gauge-fixed linearisation** `L` of the Kapustin–Witten equations on the flat half-space at
the fields `(A, φ)`, applied to the pair of one-forms `(a, ϕ)`: the part that is linear in `(a, ϕ)`
of the left sides `F - φ ∧ φ + ⋆ d_A φ` and `d_A ⋆ φ` at `(A + a, φ + ϕ)`, and the left side
`-∑ (D_μ a_μ + [φ_μ, ϕ_μ])` of the gauge condition.

See more: mazzeo-witten-nahm-pole-boundary p.6
Convention: one-forms are given by their components in the coordinates `(x⁰, x¹, x², y)`, oriented in this order; the gauge condition has the sign of the formal adjoint of `u ↦ (d_A u, [φ, u])`, minus that of the source; values are meant where `y > 0` and `a`, `ϕ` are differentiable. -/
def halfSpaceLinearization (A φ a ϕ : Coord → Fin 4 → 𝔸) (z : Coord) : Target 𝔸 :=
  jetLinearization 1 0 (A z) (φ z) (jet a z, jet ϕ z)

/-- The pair of one-forms `(a, ϕ)` is a **solution of the linearised equations** on the half-space
at the fields `(A, φ)`: it is continuously differentiable and `L (a, ϕ) = 0` for `y > 0`.

See more: mazzeo-witten-nahm-pole-boundary p.6
Convention: solutions in the classical sense; the gauge condition is one of the equations; no condition at the boundary or at infinity. -/
def IsLinearizedSolution (A φ a ϕ : Coord → Fin 4 → 𝔸) : Prop :=
  ContDiffOn ℝ 1 a {z | 0 < z 3} ∧ ContDiffOn ℝ 1 ϕ {z | 0 < z 3} ∧
    ∀ z : Coord, 0 < z 3 → halfSpaceLinearization A φ a ϕ z = 0

/-- The **linearisation at the Nahm pole**: the operator `L` at the solution `A = 0`,
`φ = ∑ tₐ dxᵃ / y` of the Kapustin–Witten equations on the half-space.

See more: mazzeo-witten-nahm-pole-boundary p.12
Convention: with the gauge condition `∑ ∂_μ a_μ + ∑ [tₐ, ϕₐ] / y = 0`; meant for a triple with `[t₁, t₂] = t₃` and cyclically. -/
def nahmPoleLinearization (t : Fin 3 → 𝔸) (a ϕ : Coord → Fin 4 → 𝔸) : Coord → Target 𝔸 :=
  halfSpaceLinearization 0 (nahmPole t fun _ => 1) a ϕ

end Published3.KapustinWitten

end
