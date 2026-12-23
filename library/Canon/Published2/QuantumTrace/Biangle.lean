import Canon.Published2.VertexModel

/-!
# The vertex model of the biangle

A biangle is a strip between two parallel edges. Bonahon and Wong attach a number to every tangle
over it whose ends on the two edges have states. This number is a state sum of the Kauffman bracket:
the diagram is cut into pieces with one crossing, maximum or minimum each, and the labels are the
two signs.

## Main definitions

* `Published2.QuantumTrace.capWeight w`: the weights of a maximum, an arc with both ends on the
  bottom edge.
* `Published2.QuantumTrace.crossWeight w s`: the weights of a crossing.
* `Published2.QuantumTrace.biangleModel w`: the vertex model.
-/

namespace Published2.QuantumTrace

variable {R : Type*} [CommRing R] (w : Rˣ)

/-- The trace of an arc of the biangle with both ends on the bottom edge, where the left end has the
state `ε₁` and the right end the state `ε₂`: it is `w` for the states `-` and `+`, and `-w⁵` for the
states `+` and `-`, and `0` for two equal states.

See more: bonahon-wong-quantum-traces p.17
See more: bonahon-wong-quantum-traces p.28
Convention: the parameters are `A = w⁻²`, `α = -w⁻⁵` and `β = w⁻¹`, and the strip of the source is turned clockwise, so that its right edge is at the bottom. -/
def capWeight (ε₁ ε₂ : ℤˣ) : R :=
  if ε₁ = ε₂ then 0 else if ε₁ = -1 then w else -w ^ 5

/-- The trace of a crossing in the biangle with the states `x` at the ends on the top edge and `y`
at the ends on the bottom edge. A crossing is replaced by its two smoothings, with the coefficients
of the Kauffman bracket for `A = w⁻²`: the coefficient of the two vertical strands is `A` and that
of the other smoothing `A⁻¹` if the strand from the bottom left to the top right passes over
(`s = 1`), and the other way round if it passes under (`s = -1`).

See more: bonahon-wong-quantum-traces p.23
See more: bonahon-wong-quantum-traces p.28 -/
def crossWeight (s : ℤˣ) (x y : Fin 2 → ℤˣ) : R :=
  ↑(w ^ (-2 * (s : ℤ))) * (if x = y then 1 else 0) +
    ↑(w ^ (2 * (s : ℤ))) * (capWeight w⁻¹ (x 1) (x 0) * capWeight w (y 0) (y 1))

/-- The vertex model for tangles in the biangle. Its labels are the two states. A maximum and a
crossing have the weights `capWeight` and `crossWeight`, and a minimum, an arc with both ends on the
top edge, has the inverse weights of a maximum. The entries of the operator of a tangle diagram are
the traces of the tangle with given states at its ends.

See more: bonahon-wong-quantum-traces p.16
See more: bonahon-wong-quantum-traces p.19
See more: bonahon-wong-quantum-traces p.28 -/
def biangleModel : VertexModel ℤˣ R where
  weight
    | .id => fun (x y : Fin 1 → ℤˣ) => if x 0 = y 0 then 1 else 0
    | .crossPos => crossWeight w 1
    | .crossNeg => crossWeight w (-1)
    | .max => fun _ (y : Fin 2 → ℤˣ) => capWeight w (y 0) (y 1)
    | .min => fun (x : Fin 2 → ℤˣ) _ => capWeight w⁻¹ (x 1) (x 0)
  weight_id _ _ := rfl

end Published2.QuantumTrace
