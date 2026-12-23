import Canon.Published2.IsingBraiding

/-!
# The parameters of the braiding of the Ising anyons

## Main definition

* `Published2.IsingBraiding.solutions`: the combinations of the parameters `θ`, `α` and `κ` for
  which the braiding rules of the Ising anyons solve the equations of the hexagon identities.
-/

namespace Published2.IsingBraiding

open Anyon.Ising

/-- The *solutions* of the system that the hexagon identities impose on the exchanges of the Ising
anyons, given by their parameters: the combinations `(θ, α, κ)` for which the braiding rules with
the phase `θ` and the sign `α` solve the equations for the sign `κ`.

See more: kitaev-anyons p.40
Convention: `θ`, `α` and `κ` may be any complex numbers; the equations make `θ` a phase and the other two signs. -/
def solutions : Set (ℂ × ℂ × ℂ) :=
  {p | SolvesHexagons p.2.2 (kitaevR p.1 p.2.1 p.2.2)}

end Published2.IsingBraiding
