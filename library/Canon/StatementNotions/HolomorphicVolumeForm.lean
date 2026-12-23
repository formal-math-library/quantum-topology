import Canon.Geometry.Conifold.ResolvedConifold
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Holomorphic volume forms on the resolved conifold

## Main definition

* `StatementNotions.IsHolomorphicVolumeForm`: the nowhere vanishing holomorphic three-forms of the
  resolved conifold, the second half of a Calabi–Yau structure after a Kähler form.
-/

open ConifoldTransition
open scoped ContDiff

namespace StatementNotions

/-- A **holomorphic volume form** on the resolved conifold, given as the restriction of a smooth
complex three-form `Ω` of the ambient space: on tangent vectors it is closed, complex linear for
the complex structure, and nowhere zero.

A form of type `(3, 0)` on a complex threefold is holomorphic exactly when it is closed.

See more: standard textbooks
Convention: forms are restrictions of smooth forms of the ambient vector space, as for `IsKahlerForm`; holomorphic is said as closed and complex linear. -/
def IsHolomorphicVolumeForm (Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ) : Prop :=
  ContDiff ℝ ∞ Ω ∧ ∀ x ∈ resolvedConifold,
    (∀ v : Fin 4 → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), (∀ i, v i ∈ resolvedConifoldTangent x) →
      extDeriv Ω x v = 0) ∧
    (∀ u ∈ resolvedConifoldTangent x, ∀ v ∈ resolvedConifoldTangent x,
      ∀ w ∈ resolvedConifoldTangent x,
      Ω x ![complexStructure x u, v, w] = Complex.I * Ω x ![u, v, w]) ∧
    ∃ u ∈ resolvedConifoldTangent x, ∃ v ∈ resolvedConifoldTangent x,
      ∃ w ∈ resolvedConifoldTangent x, Ω x ![u, v, w] ≠ 0

end StatementNotions
