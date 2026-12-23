/-
The k-degree bounds of the arrow polynomial: proofs.
-/
import Canon.Virtual.ArrowPolynomial.Statements
import Canon.Virtual.ArrowPolynomial.Proofs.Invariance
import Canon.Lemmas.Virtual.Arrow.LinkBounds
import Canon.Lemmas.Virtual.Arrow.GenusLoops

/-!
# The virtual crossing number and the supporting genus

The two bounds on the `k`-degree of the arrow polynomial, for virtual links.
-/

namespace Virtual.OrientedDiagram

/-- The maximal `k`-degree of the arrow polynomial of every diagram of a virtual link is at most the
virtual crossing number of the link.

Route: as the source. Label the two directions along the loops of a state; its arrow numbers add up
to an intersection number of the two labels (`Virtual.Arrow.StateSplice.exists_flows`, the lemma
before the theorem), which is at most the number of virtual crossings
(`Virtual.Arrow.loopSums_sum_le`), because the intersection numbers at all crossings, classical and
virtual, add up to zero (`Diagram.PD.IsPlanar.sum_flowMeet_eq_zero`, for the source's equality of
its two linking numbers). The polynomial is the same for all diagrams of the link
(`Virtual.OrientedDiagram.arrowPolynomial_invariant_proved`). Departure: flows along the labelled
edges replace the link made from the state and its linking number. -/
theorem kDegree_arrowPolynomial_le_virtualCrossingNumber_proved (X Y : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) (h : X.Equivalent Y) :
    kDegree Y.arrowPolynomial ≤ X.virtualCrossingNumber :=
  kDegree_le_virtualCrossingNumber_of_invariant X Y
    (fun Z => (arrowPolynomial_invariant_proved X Z hX).1) h

/-- A virtual link whose arrow polynomial has positive `k`-degree has positive supporting genus:
no diagram of it is classical.

Route: departs from the source's proof for classical diagrams, which turns the diagram into a
braid: on a carrier of genus zero the two flows of a state have intersection number zero
(`Virtual.Arrow.loopSums_sum_eq_zero_of_hasPotentials`), so no braid is used; the passage to the
link is `Virtual.OrientedDiagram.arrowPolynomial_invariant_proved`. -/
theorem one_le_supportingGenus_proved (X : OrientedDiagram) (hX : 0 < X.code.numComponentsB)
    (hk : 1 ≤ kDegree X.arrowPolynomial) :
    1 ≤ X.supportingGenus ∧ X.virtualCrossingNumber ≠ 0 :=
  one_le_supportingGenus_of_invariant X (fun Z => (arrowPolynomial_invariant_proved X Z hX).1)
    (fun Z hZ s => Multiset.sum_eq_zero_iff.2 fun _ hn =>
      Arrow.loopSums_smooth_eq_zero_of_genus_eq_zero Z.toLinkDiagram Z.orientation hZ s hn) hk

end Virtual.OrientedDiagram
