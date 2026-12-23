/-
Link cobordisms with product collars.
-/
import Canon.Knot.SurfaceInFourSpace

/-!
# Collared link cobordisms

A link cobordism from `L₀` to `L₁` is a surface in `ℝ³ × [0, 1]` that ends in `L₀` at the height `0`
and in `L₁` at the height `1`.  It is collared when it rises vertically from `L₀` and arrives
vertically at `L₁`.  Collared cobordisms can be stacked.

## Main definition

* `Published3.IsCollared S`: the link cobordism `S` has product collars at both ends.
-/

open scoped Manifold

namespace Published3

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` from `L₀` to `L₁` is **collared**: for some `ε > 0` its part between the
heights `0` and `ε` is the product `L₀ × [0, ε]`, and its part between the heights `1 - ε` and `1`
is the product `L₁ × [1 - ε, 1]`.

See more: glw-annular-khovanov-homology p.39
See more: standard notion (link cobordisms that are products near both ends)
Convention: the cobordism lies in `ℝ³ × [0, 1]` and need not avoid the axis, as it does for the annular links of the source. -/
def IsCollared (S : Knot.SurfaceInFourSpace L₀ L₁) : Prop :=
  ∃ ε > 0, (∀ t ∈ Set.Icc 0 ε, ∀ x, (x, t) ∈ S.surface ↔ x ∈ L₀.carrier) ∧
    ∀ t ∈ Set.Icc (1 - ε) 1, ∀ x, (x, t) ∈ S.surface ↔ x ∈ L₁.carrier

end Published3
