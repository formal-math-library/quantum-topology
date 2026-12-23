/-
The linking matrix of a framed link after surgery on an unknotted component with framing `±1`.
-/
import Mathlib.Data.Matrix.Basic

/-!
# Blowing down a linking matrix

Surgery on an unknotted component `U` with framing `±1` removes `U` from a framed link of the
3-sphere and gives a full twist to the strands that run through it. The linking numbers and framings
of the other components change by products of their linking numbers with `U`.

* `Published3.blowDownMatrix E ε l`: the linking matrix after the surgery.
-/

namespace Published3

/-- The **linking matrix after a blow-down**. Let `E` be the linking matrix of some components of a
framed link of the 3-sphere, with the framings on the diagonal, and let `l i` be their linking
numbers with a further component, an unknot with framing `ε = ±1`. When the unknot is blown down, by
a full twist of sign `-ε` along a disc that it bounds, the components `i` and `j` get the linking
number `E i j - ε * l i * l j`, and the component `i` gets the framing `E i i - ε * l i ^ 2`.

Original citation: Gompf, Stipsicz, 4-Manifolds and Kirby Calculus.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297) -/
def blowDownMatrix {ι : Type*} (E : Matrix ι ι ℤ) (ε : ℤˣ) (l : ι → ℤ) : Matrix ι ι ℤ :=
  .of fun i j => E i j - ε * l i * l j

end Published3
