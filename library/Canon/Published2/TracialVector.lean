/-
Separating tracial vectors of a von Neumann algebra.
-/
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Separating tracial vectors

A von Neumann algebra of operators on a Hilbert space has a faithful trace when some unit vector is
tracial and separating for it.  The vector of the unit in the standard representation on `L²(M)` is
one, and so is the vector of the neutral element for the von Neumann algebra of a discrete group.

## Main definitions

* `Published2.IsSeparatingTracialVector M ξ`: `ξ` is a separating tracial unit vector of `M`.
-/

open scoped InnerProductSpace

namespace Published2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A *separating tracial vector* of a von Neumann algebra `M` of operators on a Hilbert space `H`:
a unit vector `ξ` of `H` for which the vector functional `x ↦ ⟪ξ, x ξ⟫` is a trace on `M`, and such
that zero is the only operator of `M` that kills `ξ`.

See more: standard textbooks -/
structure IsSeparatingTracialVector (M : VonNeumannAlgebra H) (ξ : H) : Prop where
  /-- The vector has length one. -/
  norm_eq_one : ‖ξ‖ = 1
  /-- Its vector functional is a trace. -/
  inner_mul_comm : ∀ x ∈ M, ∀ y ∈ M, ⟪ξ, (x * y) ξ⟫_ℂ = ⟪ξ, (y * x) ξ⟫_ℂ
  /-- It is separating. -/
  eq_zero : ∀ x ∈ M, x ξ = 0 → x = 0

end Published2
