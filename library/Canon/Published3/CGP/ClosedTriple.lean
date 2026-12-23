/-
The triple of a closed oriented 3-manifold without a ribbon graph.
-/
import Canon.Lemmas.RibbonGraph.VoidComplement
import Canon.Published3.CGP.ColouredTriple

/-!
# The triple `(M, ∅, ω)`

A closed oriented 3-manifold `M` with a class `ω` of `H¹(M; ℂ/2ℤ)` is a triple with the empty ribbon
graph.  On these triples the invariants of the unrolled quantum group of `sl(2)` are invariants of
closed 3-manifolds with a cohomology class.

## Main definition

* `Published3.ColouredTriple.ofClosed r M w`: the triple `(M, ∅, w)` at level `r`.
-/

open AlgebraicTopology BordismB RibbonGraphB
open QuantumGroup.UnrolledSl2 (WeightModuleB)

noncomputable section

namespace Published3

/-- The triple `(M, ∅, w)` of a closed oriented 3-manifold `M` with the empty ribbon graph and a
class `w` of `H¹(M; ℂ/2ℤ)`, which is read in the complement of the empty graph, that is in `M`.

See more: bcgp-non-semisimple-tqft p.52 -/
def ColouredTriple.ofClosed (r : ℕ) [NeZero r] (M : ClosedOrientedManifold 3)
    (w : singularCohomologyB ℤ M.carrier (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    ColouredTriple r where
  manifold := M
  graph := InManifold.void M.orientation
  cohomologyClass := singularCohomologyB.map ℤ _ 1
    (InManifold.voidComplVal (WeightModuleB r) M.orientation) w

end Published3

end
