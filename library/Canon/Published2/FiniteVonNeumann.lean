/-
Finite von Neumann algebras and the 2-norm of a trace.
-/
import Canon.Published2.GNS
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Finite von Neumann algebras

A finite von Neumann algebra can be given without a Hilbert space: it is a C*-algebra with a
faithful trace whose unit ball is complete for the metric of the trace.

## Main definitions

* `Published2.TracialState.twoNorm τ`: the 2-norm of a tracial state.
* `Published2.FiniteVonNeumannAlgebra M`: finite von Neumann algebras.
-/

open scoped ComplexOrder Topology
open Filter

noncomputable section

namespace Published2

/-- The **2-norm** `‖a‖₂ = √τ(a* a)` of an element `a` with respect to a tracial state `τ`.

See more: banica-principles-operator-algebras p.277 -/
def TracialState.twoNorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (τ : TracialState A) (a : A) : ℝ :=
  √(τ (star a * a)).re

/-- A **finite von Neumann algebra**: a unital C*-algebra `M` with a tracial state `τ` that does not
vanish at `a* a` for `a ≠ 0`, such that every sequence of elements of norm at most one that is a
Cauchy sequence for the 2-norm of `τ` has a limit for this 2-norm, again of norm at most one.

See more: jones-morrison-snyder-index-5 p.6
Convention: the trace is part of the structure. -/
structure FiniteVonNeumannAlgebra (M : Type*) [CStarAlgebra M] extends TracialState M where
  /-- The trace is faithful. -/
  pos : ∀ a, a ≠ 0 → 0 < toLinearMap (star a * a)
  /-- The unit ball is complete for the 2-norm. -/
  complete : ∀ u : ℕ → M, (∀ n, ‖u n‖ ≤ 1) →
    (∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, toTracialState.twoNorm (u i - u j) < ε) →
    ∃ a, ‖a‖ ≤ 1 ∧ Tendsto (fun n => toTracialState.twoNorm (u n - a)) atTop (𝓝 0)

end Published2

end
