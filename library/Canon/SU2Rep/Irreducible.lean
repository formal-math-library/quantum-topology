import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Irreducible representations of a group in `SU(2)`

A representation of a group `Γ` in `SU(2)` is a monoid homomorphism
`Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ`.  Through it `Γ` acts on the column vectors `ℂ²`,
and the representation is irreducible when this action has no invariant line.

## Main definitions

* `SU2Rep.IsIrreducible ρ`: the only subspaces of `ℂ²` stable under all `ρ γ` are `0` and `ℂ²`.
-/

open Matrix

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- A representation `ρ` of a group `Γ` in `SU(2)` is irreducible when every complex subspace
of `ℂ²` that is mapped into itself by all the matrices `ρ γ` is zero or the whole of `ℂ²`.

See more: sikora-character-varieties p.6 -/
def IsIrreducible (ρ : Γ →* ↥(specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∀ W : Submodule ℂ (Fin 2 → ℂ),
    (∀ (γ : Γ), ∀ v ∈ W, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤

end SU2Rep
