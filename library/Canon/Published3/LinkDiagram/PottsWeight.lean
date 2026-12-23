import Canon.Published3.LinkDiagram.TaitGraph

/-!
# The Potts weights of the crossings of a link diagram

The Kauffman bracket of a link diagram is the partition function of a Potts model. The spins sit on
the black regions of a checkerboard colouring, and every crossing is an interaction between the two
black regions that meet there.

## Main definitions

* `Published3.LinkDiagram.joinWeight δ s t`: the weight of joining two regions.
* `Published3.LinkDiagram.pottsWeight D χ A δ c s t`: the weight of a crossing.
-/

namespace Published3.LinkDiagram

open Diagram

variable {R C : Type*} [DecidableEq C]

/-- The weight of a smoothing that joins two regions with the spins `s` and `t`: it is `δ` for equal
spins and `0` for different ones. -/
def joinWeight [Zero R] (δ : R) (s t : C) : R :=
  if s = t then δ else 0

/-- The **Potts weight of the crossing** `c` of a link diagram with the checkerboard colouring `χ`,
where `s` and `t` are the spins of the two black regions that meet at `c`. It is `A` times the
weight of the `A`-smoothing plus `A⁻¹` times the weight of the `B`-smoothing: the one that joins the
two black regions has the weight `joinWeight δ s t`, and the one that separates them has the weight
`1`. For `δ = -A² - A⁻²` and `δ²` values of the spins, the partition function with these weights is
the Kauffman bracket of the diagram, up to a power of `δ`.

See more: standard notion (Moffatt, Unsigned state models for the Jones polynomial, arXiv:0710.4152 (after
Kauffman, 1988); Jones, On knot invariants related to some statistical mechanical models)
Convention: `A` is any unit and `δ` any element of the ring; the smoothings are those of `Diagram.PD.smooth`. -/
def pottsWeight [Semiring R] (D : PD) (χ : D.Dart → Bool) (A : Rˣ) (δ : R) (c : D.Crossing)
    (s t : C) : R :=
  if IsPositiveEdge D χ c then A * joinWeight δ s t + ↑A⁻¹ else A + ↑A⁻¹ * joinWeight δ s t

end Published3.LinkDiagram
