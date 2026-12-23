/-
The Kauffman bracket of the parallels of a long knot diagram, with a box at the cut.
-/
import Canon.Published3.LongKnot.Diagram
import Canon.Published3.VirtualTangle.Cable
import Canon.Published3.VirtualTangle.CloseUp
import Canon.Published3.VirtualTangle.StateWeight
import Canon.TemperleyLieb.Algebra

/-!
# The bracket of a parallel with a box

The coloured Jones polynomial of a knot is the Kauffman bracket of a parallel of the knot with an
element of the Temperley–Lieb algebra inserted.  A long knot diagram, that is a knot diagram cut
open, leaves a place for a box that holds this element.

## Main definitions

* `Published3.VirtualTangleDiagram.throughBox`: a diagram closed up through a Temperley–Lieb
  diagram.
* `Published3.LongKnotDiagram.cableBracket`: the bracket of the `N`-parallel with a box at the cut.
-/

namespace Published3

open TemperleyLiebB

/-- The ends of a diagram with two groups of `N` ends, as the points of a box that lies outside the
diagram: the ends `0`, …, `N - 1` are joined to the top points from left to right, and the others to
the bottom points from right to left. -/
def boxEnd (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    (finSumFinEquiv.trans (finCongr (two_mul N).symm)))

/-- A diagram closed up through a box outside it that holds the Temperley–Lieb diagram `E`. -/
def VirtualTangleDiagram.throughBox {N : ℕ} (D : VirtualTangleDiagram (2 * N))
    (E : TemperleyLiebB.Diagram N N) : VirtualTangleDiagram 0 :=
  D.closeUp (fun q => boxEnd N (E.1 ((boxEnd N).symm q)))
    (fun q => by rw [Equiv.symm_apply_apply, E.2.1, Equiv.apply_symm_apply])
    fun q h => E.2.2.1 _ ((boxEnd N).eq_symm_apply.2 h)

/-- **The Kauffman bracket of the `N`-parallel of a long knot diagram with a box at the cut**, as a
linear functional on the Temperley–Lieb algebra of the box.  The strands of the parallel leave the
long knot diagram at its second end, pass through the box from the bottom to the top and return to
the first end. If the box holds a diagram `E`, this is a closed diagram, and its Kauffman bracket,
the sum of the weights of its states, is the value at `E`.  At the Jones–Wenzl idempotent the value
is the unreduced coloured Jones polynomial of the closed knot, up to a factor that depends on the
framing.

See more: armond-head-tail-conjecture p.7
Convention: a circle has the bracket `-A ^ 2 - A ^ (-2)` and the empty diagram the bracket `1`; the source inserts only the Jones–Wenzl idempotent, here any element of the algebra may be inserted. -/
noncomputable def LongKnotDiagram.cableBracket {R : Type*} [CommRing R] (K : LongKnotDiagram)
    (N : ℕ) (A : Rˣ) : TL R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) N →ₗ[R] R :=
  (TL.basis R _ N).constr R fun E => ∑ s, ((K.cable N).throughBox E).stateWeight (A : R) (↑A⁻¹ : R)
    (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) s

end Published3
