/-
The Gauss diagram of the virtual trefoil.
-/
import Canon.GaussDiagram.Basic
import Mathlib.Data.Fintype.Prod

/-!
# The virtual trefoil

If one of the three crossings of the standard diagram of a trefoil is made virtual, a diagram of the
virtual trefoil arises.  It has two classical crossings, which the knot passes in the order first,
second, first, second.

## Main definitions

* `Published2.VirtualLink.virtualTrefoilDiagram s`: the Gauss diagram of the virtual trefoil whose
  crossings have the sign `s`.
-/

namespace Published2.VirtualLink

/-- The **Gauss diagram of the virtual trefoil** with two crossings of the sign `s`: one circle on
which the tails of two arrows are followed by their heads, in the same order.  So the knot passes
over at both crossings first, and then under at both.

See more: sawollek-alexander-conway-polynomials p.5
Convention: the virtual trefoil comes from the right-handed trefoil for `s = 1`, as in the source, and from the left-handed one for `s = -1`. -/
def virtualTrefoilDiagram (s : ℤˣ) : GaussDiagramB 1 where
  arrows := 2
  circle _ := ↑[GaussDiagramB.tail (0 : Fin 2), GaussDiagramB.tail 1, GaussDiagramB.head 0,
    GaussDiagramB.head 1]
  nodup := by decide
  mem_iff := by decide
  sign _ := s

end Published2.VirtualLink
