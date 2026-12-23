/-
The identity cobordism of a link and the composition of link cobordisms.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack

/-!
# Composition of link cobordisms

Link cobordisms can be composed when one ends in the link in which the other begins.  The product of
a link with the interval is neutral for the composition, up to isotopy.

## Main definitions

* `Published3.LinkCobordism.identity L`: the identity cobordism `L × [0, 1]`.
* `Published3.LinkCobordism.comp S S'`: the cobordism `S` followed by `S'`.
-/

open scoped Manifold

noncomputable section

namespace Published3.LinkCobordism

/-- The **identity cobordism** of the link `L` of `ℝ³`: the product `L × [0, 1]`, a link cobordism
from `L` to itself, oriented by the direction of `L` followed by the direction of the interval.

See more: lawson-lipshitz-sarkar-burnside p.78
See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.55
Convention: the factor `[0, 1]` is written last; (direction of the link, upward vector) is a positive frame. -/
def identity {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.LinkCobordism L L :=
  Knot.LinkCobordism.cylinder L

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}

/-- The **composition** `S' ∘ S` of the link cobordisms `S` from `L₀` to `L₁` and `S'` from `L₁` to
`L₂`: the link cobordism from `L₀` to `L₂` obtained by stacking `S'` on `S`, each squeezed into one
half of the interval `[0, 1]`.  Both are products near the link `L₁` in which they meet.

See more: lawson-lipshitz-sarkar-burnside p.78
See more: bar-natan-tangles-cobordisms p.29
See more: bar-natan-tangles-cobordisms p.55
Convention: the cobordism that comes first in time is the first argument; the two halves are `[0, 1/2]` and `[1/2, 1]`, filled at constant speed. -/
def comp (S : Knot.LinkCobordism L₀ L₁) (S' : Knot.LinkCobordism L₁ L₂) :
    Knot.LinkCobordism L₀ L₂ :=
  S.stack S'

end Published3.LinkCobordism
