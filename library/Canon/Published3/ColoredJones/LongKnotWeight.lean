/-
The state sum of a long knot coloured by the Verma module of variable highest weight.
-/
import Canon.Published3.ColoredJones.LargeColour
import Canon.Published3.QuantumSl2.LinkStateSum

/-!
# State sums of long knots in variable colour

The coloured Jones polynomials of a knot in all colours at once come from a vertex model whose edges
are labelled by the basis vectors `v⁰, v¹, v², …` of the Verma module of quantum `sl₂` with variable
highest weight. The knot has to be cut open on one edge, which carries no weight: the sum over the
labels of the other edges then is the scalar by which the long knot acts on the module.

## Main definitions

* `Published3.LargeColour.crossingWeight`: the weight of a crossing.
* `Published3.LargeColour.longKnotWeight`: the weight of a labelling.
-/

open Diagram

namespace Published3.LargeColour

variable {k : Type*} [CommRing k] {D : PD}

/-- The weight of the crossing `c` of an oriented diagram in variable colour, for the labels `ℓ` at
its four darts. The crossing is turned so that both strands run upwards. If the labels are then `i`
and `j` at the lower ends and `a` and `b` at the upper ends, from left to right, the weight is the
coefficient of `vᵃ ⊗ vᵇ` in the image of `vⁱ ⊗ vʲ` under the large colour R-matrix `Ř` at a positive
crossing and under its inverse at a negative one. The inverse is `Ř` at `q⁻¹` and `x⁻¹`, with the
two tensor factors exchanged before and after.

See more: park-large-color-r p.5
See more: park-large-color-r p.7 -/
def crossingWeight (s z : kˣ) (o : D.Orientation) (c : D.Crossing) (ℓ : ZMod 4 → ℕ) : k :=
  let i := QuantumSl2.lowerLeft o c
  if D.sign o c = 1 then rMatrix s z (ℓ (i + 3), ℓ (i + 2)) (ℓ i, ℓ (i + 1))
  else rMatrix s⁻¹ z⁻¹ (ℓ (i + 2), ℓ (i + 3)) (ℓ (i + 1), ℓ i)

/-- The weight of the labelling `ℓ` in the state sum of a **long knot in variable colour**. The long
knot is given by an oriented diagram `D` of a knot and the edge `e₀` on which it is cut open. The
edges are labelled by natural numbers `a`, for the basis vectors `vᵃ` of the Verma module of quantum
`sl₂` of variable highest weight; both ends of the long knot have the label of `e₀`. The diagram is
drawn with both strands of every crossing running upwards, and then the edge `e` makes `t e` full
turns counterclockwise. The weight is the product of the entries of the R-matrix or its inverse at
the crossings and of the weights `(x^{1/2} q^(-a-1/2))^(-t e)` of the edges `e` with label `a`. The
edge `e₀` is left out.

See more: park-large-color-r p.6
See more: garoufalidis-le-nahm-sums p.13
Convention: `s` and `z` are units of any commutative ring, for `q^{1/2}` and `x^{1/2}`; the code of a diagram does not record the turns `t` of the edges, so they are given; the framing factor `q^((n²-1)/4)` of the R-matrix is left out. -/
noncomputable def longKnotWeight (s z : kˣ) (o : D.Orientation) (t : D.Edge → ℤ) (e₀ : D.Edge)
    (ℓ : D.Edge → ℕ) : k :=
  vertexStateWeight D (S := fun _ => ℕ) (crossingWeight s z o)
    (fun e a => if e = e₀ then 1 else pivotalWeight s z (-t e) a) ℓ

end Published3.LargeColour
