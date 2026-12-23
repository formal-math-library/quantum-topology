/-
The universal quantum invariant of bottom tangles for the h-adic quantum group.
-/
import Canon.Hadic.BottomTangleInvariant
import Canon.QuantumGroup.UhUniversalRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhCartan
import Canon.QuantumInvariant.WeightForm

/-!
# The universal quantum invariant `J_T` of `U_h(𝔤)`

The quantized enveloping algebra `U_h(𝔤)` is a ribbon Hopf algebra, complete for the `h`-adic
topology.  Its universal invariant attaches to a bottom tangle `T` with `n` components an
element `J_T` of the completed tensor power `U_h(𝔤)^{⊗̂ n}`.  This file specialises the universal
invariant `Hadic.bottomTangleInvariant` of a topological ribbon Hopf algebra to the antipode, the
universal R-matrix and the balanced element of `U_h(𝔤)`.

## Main definition

* `QuantumGroup.UhB.universalInvariant k C hC w T n`: the universal invariant of the bottom
  tangle with `n` components drawn by the sliced word `T`, for the universal R-matrix along the
  longest reduced word `w`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The universal quantum invariant `J_T` of the bottom tangle with `n` components drawn by the
sliced word `T`, for the quantized enveloping algebra `U_h(𝔤)` of a Cartan datum `C` of finite
type: an element of the completed tensor power `U_h(𝔤)^{⊗̂ n}`.  Here `U_h(𝔤)` is the `h`-adic
quantum group `UhB k C (halfParameter k)` at `v = e^{h/2}`, and `J_T` is the universal invariant
`Hadic.bottomTangleInvariant` for its ribbon Hopf algebra structure:

* the antipode `S`;
* the universal R-matrix `R = D Θ⁻¹ = ∑ α ⊗ β` along the longest reduced word `w`;
* the balanced element `g = K_{-2ρ}`, where `2ρ` is the sum of the positive roots.

At each crossing of the diagram the two factors of a term of `R`, or of `R⁻¹` at a negative
crossing, are put on the two strands, with `S` applied on a strand that is directed upwards;
`g` is put at a minimum and `g⁻¹` at a maximum through which the strand is directed from left to
right, and `1` at the other minima and maxima and on vertical lines.  Then
`J_T = ∑ x₁ ⊗ ⋯ ⊗ xₙ`, where `xᵢ` is the product of the elements on the `i`-th component, taken
in the order opposite to its direction, and the sum, over the terms of `R` and `R⁻¹` at all
crossings, converges in the `h`-adic topology.

See more: habiro-le-unified-simple-lie p.19
See more: habiro-le-unified-simple-lie p.20
See more: habiro-le-unified-simple-lie p.10
Convention: the balanced element `g = u r⁻¹` of the ribbon element of `U_h(𝔤)` is `K_{-2ρ}`, which is used here; `w` is a reduced word of the longest element of the Weyl group, as in the source; `C` is any Cartan datum of finite type and `k` any commutative `ℚ`-algebra, where the source takes a simple Lie algebra over `ℂ`; the value is meant for words `T` with `Diagram.Sliced.IsBottomTangle T n` and has no meaning for other words. -/
noncomputable def universalInvariant (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) (T : List (List Diagram.Elementary)) (n : ℕ) :
    Hadic.completedPower k (UhB k C (halfParameter k)) n :=
  Hadic.bottomTangleInvariant k (antipode k C (halfParameter k)) (universalRMatrix k C hC w)
    (rootK k C (halfParameter k) (-C.twoRho)) T n

end UhB

end QuantumGroup
