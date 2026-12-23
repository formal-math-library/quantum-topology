/-
The adiabatic transport along a path of projections.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# Adiabatic transport

A path `P` of projections of a Hilbert space, for example the spectral projections of a Hamiltonian
that varies in time, carries the range of `P(0)` to that of `P(t)` by a parallel transport.  Kato
found it as the solution of a linear differential equation for operators.

## Main definition

* `Published3.IsAdiabaticTransport`: the operators `U(t)` are the transport along `P`.
-/

namespace Published3

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The operators `U(t)` are the **adiabatic transport** along the path `P` of projections, up to
the time `τ`.  The path is continuously differentiable between the times `0` and `τ`, and there `U`
solves Kato's equation `U'(t) = [P'(t), P(t)] U(t)` with `U(0) = 1`.  The transport along the whole
piece of the path is `U(τ)`.

Original citation: Kato, On the adiabatic theorem of quantum mechanics.
See more: standard notion (Avron, Fraas, Graf, Grech, Adiabatic theorems for generators of contracting
evolutions, arXiv:1106.4661, Section 2, equation (5); Jansen, Ruskai, Seiler, Bounds for the
adiabatic approximation with applications to quantum computation, arXiv:quant-ph/0603175, Section
II, Lemma 1 (after Kato, 1950))
Convention: the operators are elements of a real normed algebra, a projection is an idempotent, and `τ` may be negative; values at other times play no role -/
structure IsAdiabaticTransport (P U : ℝ → A) (τ : ℝ) : Prop where
  /-- The values of the path are projections. -/
  isIdempotentElem : ∀ t ∈ Set.uIcc 0 τ, IsIdempotentElem (P t)
  /-- The path is continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 1 P (Set.uIcc 0 τ)
  /-- The transport begins with the identity. -/
  map_zero : U 0 = 1
  /-- Kato's equation. -/
  hasDerivWithinAt : ∀ t ∈ Set.uIcc 0 τ, HasDerivWithinAt U
    ((derivWithin P (Set.uIcc 0 τ) t * P t - P t * derivWithin P (Set.uIcc 0 τ) t) * U t)
    (Set.uIcc 0 τ) t

end Published3
