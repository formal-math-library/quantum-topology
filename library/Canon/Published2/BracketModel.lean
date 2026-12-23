import Canon.Lemmas.Links2.VertexModel.StateSum

/-!
# The vertex model of the Kauffman bracket

The Kauffman bracket of a link diagram is the state sum of a vertex model with two labels.  The
weights of a minimum and of a maximum are two matrices inverse to each other, and a crossing is
resolved into its two smoothings.

## Main definitions

* `Published2.BracketModel.minimumWeight u A`, `Published2.BracketModel.maximumWeight u A`: the
  weights of the minima and of the maxima.
* `Published2.BracketModel.model u A`: the vertex model.
-/

namespace Published2.BracketModel

variable {k : Type*} [CommRing k]

/-- The **weights of a minimum** in the vertex model of the Kauffman bracket, a pair of strands that
begins there: `u⁻¹ A` if the left strand has the label `true` and the right one `false`, `-u⁻¹ A⁻¹`
if it is the other way round, and `0` for two equal labels.

See more: gaiotto-witten-knot-invariants-four p.69
Convention: `A = q ^ (1/4)`, and the labels `true` and `false` are the charges `-` and `+`; the source has a square root `u = i` of `-1`, so the weights `-i A` and `i A⁻¹`, and other units `u` give the same state sums of links. -/
def minimumWeight (u A : kˣ) : Bool → Bool → k
  | true, false => ↑u⁻¹ * A
  | false, true => -(↑u⁻¹ * ↑A⁻¹)
  | _, _ => 0

/-- The **weights of a maximum** in the vertex model of the Kauffman bracket, a pair of strands that
ends there: `-u A` if the left strand has the label `true` and the right one `false`, `u A⁻¹` if it
is the other way round, and `0` for two equal labels.

See more: gaiotto-witten-knot-invariants-four p.69
Convention: `A = q ^ (1/4)`, and the labels `true` and `false` are the charges `-` and `+`; the source has a square root `u = i` of `-1`, so the weights `-i A` and `i A⁻¹` again, and other units `u` give the same state sums of links. -/
def maximumWeight (u A : kˣ) : Bool → Bool → k
  | true, false => -(u * A)
  | false, true => u * ↑A⁻¹
  | _, _ => 0

/-- The **vertex model of the Kauffman bracket** with parameter `A`.  It has two labels, minima and
maxima have the weights above, and a crossing is `A` times two vertical strands plus `A⁻¹` times a
maximum with a minimum above it, or the same with `A` and `A⁻¹` exchanged for the other crossing.

See more: gaiotto-witten-knot-invariants-four p.70
See more: gaiotto-witten-knot-invariants-four p.68
Convention: `A = q ^ (1/4)`, and `u = i` in the source; the weights of the crossings are those of the source, written as the sum of the two smoothings. -/
def model (u A : kˣ) : VertexModel Bool k :=
  .ofWeights (maximumWeight u A) (minimumWeight u A)
    (fun a b c d => A * (if a = c ∧ b = d then 1 else 0) +
      ↑A⁻¹ * (minimumWeight u A a b * maximumWeight u A c d))
    fun a b c d => ↑A⁻¹ * (if a = c ∧ b = d then 1 else 0) +
      A * (minimumWeight u A a b * maximumWeight u A c d)

end Published2.BracketModel
