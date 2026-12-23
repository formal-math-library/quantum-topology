import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Central characters

A representation of a group `π`, such as the fundamental group of a manifold, in `SL(2, ℂ)` takes
values in the centre when each of its matrices is `I` or `-I`. A central character of `π` is the
trace function `γ ↦ tr ρ(γ)` of such a representation `ρ`. Two representations in `SL(2, ℂ)`
define the same point of the character variety exactly when their trace functions agree, so the
trace function stands for the point.

## Main definitions

* `SL2Character.IsCentral χ`: the function `χ : π → ℂ` is a central character of `π`.
-/

open scoped MatrixGroups

namespace SL2Character

/-- A function `χ` on a group `π`, such as the fundamental group of a manifold, with complex
values is a central character when it is the trace function `γ ↦ tr ρ(γ)` of a representation
`ρ` of `π` in `SL(2, ℂ)` with values in the centre `{I, -I}`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.7
See more: detcherry-kalfagianni-sikora-small-manifolds p.9
Convention: the group `π` is arbitrary; for a manifold `M` take its fundamental group. The central character is the trace function itself, which determines the point of the character variety. -/
def IsCentral {π : Type*} [Group π] (χ : π → ℂ) : Prop :=
  ∃ ρ : π →* SL(2, ℂ), (∀ γ, ρ γ = 1 ∨ ρ γ = -1) ∧
    ∀ γ, χ γ = Matrix.trace (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)

end SL2Character
